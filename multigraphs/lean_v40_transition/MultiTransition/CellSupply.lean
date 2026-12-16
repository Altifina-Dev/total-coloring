import MultiTransition.CutTests
import MultiRestore.Eligible
import MultiEntry.Origin
import MultiSwitch.Stock
import MultiSwitch.Issued

/-! Supply the geometric hypotheses for the tests of joined sets.
Only issued names touch a cell. The remaining names have both endpoints
in the padding, outside all the cells. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C I : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {O S : Finset E} {L Z : I → Finset V} {j N : ℕ} {a b η : ℝ}

theorem cell_degree (gr : T.Ground j b η) (stock : Switch.Stock G O S L Z)
    (left : ∀ i, L i ⊆ T.pad) (right : ∀ i, Z i ⊆ T.pad)
    (cover : univ ⊆ O ∪ S) (ad : a ≤ T.D)
    (past : ∀ x, ((G.star (O \ T.A) x).card:ℝ) ≤ a)
    (i : J) (x : V) (cell : P.cell x = some i) : G.deg x ≤ 2*T.D := by
  have out : x ∉ T.pad := by
    intro hit
    have eq := (P.cells x).mpr (gr.pad hit)
    rw [cell] at eq
    contradiction
  refine le_trans (card_le_card ?_) (Switch.issued_cap gr ad past x)
  intro e he
  obtain ⟨hu,inc⟩ := G.mem_star.mp he
  refine G.mem_star.mpr ⟨?_,inc⟩
  rcases mem_union.mp (cover hu) with issued | slot
  · exact issued
  have h : (G.view S).Adj (G.a e) (G.b e) := ⟨e,slot,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨l,hl⟩ := ((stock.all _ _).mp h).2
  have ends : G.a e ∈ T.pad ∧ G.b e ∈ T.pad := by
    rcases hl with ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨left l u,right l v⟩
    · exact ⟨right l v,left l u⟩
  exact (out (inc.elim (fun eq => eq ▸ ends.1) (fun eq => eq ▸ ends.2))).elim

variable [DecidableEq J] {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ u θ z t : ℝ}
    {Y : G₀.Extraction T.D n N m α ρ u β γ} {Z₀ : Y.later.Tests}

theorem cell_size (lay : T.Layout Y Z₀ η θ)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (sc : Entry.FirstScale p T.μ j T.D b η θ z t)
    (bound : ∀ i, (((T.layer T.A T.D).B i).card:ℝ) ≤ numberBound T.μ T.D (2*η*T.D^2) θ)
    (i : J) : (univ.filter fun x => P.cell x = some i).card ≤ T.D^3 := by
  have eq : univ.filter (fun x => P.cell x = some i) =
      (T.layer T.A T.D).B i ∪ assigned P i := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_union,T.mem_B,assigned]
    tauto
  have mp : 0 < (T.μ:ℝ) := Nat.cast_pos.mpr s.mp
  have narrow := (lt_div_iff₀ (by positivity : 0 < 2*(T.μ:ℝ))).mp
    (lt_of_le_of_lt (le_add_of_nonneg_left s.bn) s.room)
  have pay : 11*(T.μ:ℝ)*η ≤ 3 := by linarith only [narrow]
  have high : (assigned P i).card ≤ 3*T.D := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (Entry.high_bound T lay s.en i).trans (mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg _))
  rw [eq]
  refine (card_union_le _ _).trans ((Nat.add_le_add (Restore.group_card T s sc bound i) high).trans ?_)
  have four : 4 ≤ T.D^2 := Nat.pow_le_pow_left sc.big 2
  rw [pow_succ T.D 2]
  exact le_trans (by omega : T.D + 3*T.D ≤ 4*T.D) (Nat.mul_le_mul_right _ four)

theorem cell_tests [Fintype J] (A : Finset E) (lay : T.Layout Y Z₀ η θ)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (sc : Entry.FirstScale p T.μ j T.D b η θ z t)
    (bound : ∀ i, (((T.layer T.A T.D).B i).card:ℝ) ≤ numberBound T.μ T.D (2*η*T.D^2) θ)
    (gr : T.Ground j b η) (stock : Switch.Stock G O S L Z)
    (left : ∀ i, L i ⊆ T.pad) (right : ∀ i, Z i ⊆ T.pad)
    (cover : univ ⊆ O ∪ S) (ad : a ≤ T.D)
    (past : ∀ x, ((G.star (O \ T.A) x).card:ℝ) ≤ a)
    (cap : ∀ x, (G.star A x).card ≤ T.D) (jd : j ≤ T.D) :
    (∀ x, ((cutTests P A j).filter fun R => x ∈ Rounding.scope G R).card ≤ T.D^(6*j*j+j+10)) ∧
    ∀ R ∈ cutTests P A j, R.card ≤ T.D^(6*j*j+j+10) :=
  cutTests_bounds P A j sc.big (cell_size lay s sc bound)
    (cell_degree gr stock left right cover ad past) cap jd

end
end MultiTotal.Transition
