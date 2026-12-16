import MultiType.Side
import MultiType.Cycle
import MultiType.Large
import MultiType.ShortApply

/-! The two order ranges give a common bound for odd supports.
One Hall argument then assigns all the unused colors. -/

namespace MultiTotal.Typed

open Finset Slots TotalColoring.Extraction TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E C I : Type} [Fintype V] [Fintype E] [Fintype C] [DecidableEq C]
    {G : Graph V E} [DecidableRel G.underlying.Adj]
    {N n d : ℕ} {a q b ρ : ℝ} {S : Finset V} {bad : V → Finset C}

theorem ordinary_labels {R : Finset E} {P : (G.spanning R).Painting C}
    (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (card : Fintype.card C = d+2) (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ 2)
    (side : Side P S bad N d a q) (np : 1/(n:ℝ) ≤ ρ/400)
    (low : ∀ x ∈ S, (1-1/(n:ℝ))*d ≤ G.edgeTo S x)
    (gap : S.card < d+2 → 2*ρ*d^2 < ((G.gaps S S).card:ℝ))
    (sparse : ∀ U : Finset V, U ⊆ S → U.card ≤ d →
      ∑ x ∈ U, degreeTo G.underlying U x ≤ (1-50*b)*d*U.card) :
    ∃ f : V → C, (∀ x ∈ S, f x ∉ bad x) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.underlying.Adj x y → f x ≠ f y) ∧
      (∀ c, ((S.filter fun x => f x = c).card:ℝ) ≤ uses N b) ∧
      (Ordinary.columns S.card (fun c => P.coverage S c +
        (S.filter fun x => f x = c).card)).card ≤ S.card := by
  have big := sz.big
  by_cases small : S.card < d+2
  · have few := side.few (by omega) sc.positive.le
    obtain ⟨f,ok,good,twice,odd⟩ := short_apply G S bad (P.coverage S) (trouble S bad d)
      card mu low (gap small) small np sz.rp sz.rs sz.large sc.positive.le sc.floor few
      (fun _ hc => rare hc) side.row
    refine ⟨f,ok,good,fun c => ?_,odd⟩
    exact le_trans (by exact_mod_cast twice c) (enough N b sz.bp sz.bs).1
  obtain ⟨f,ok,good,cnt⟩ := large G.underlying S bad card
    (by linarith only [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ (N:ℝ)+2) sz.bp sz.bs (by omega)
    (by omega) side.upper sz.high sz.grow sparse sc.save sc.positive.le side.row
    (fun x => (G.degree_underlying_le x).trans_eq (reg x))
  exact ⟨f,ok,good,cnt,(card_le_univ _).trans (by omega)⟩

set_option maxHeartbeats 1500000 in
theorem ordinary (H : Parts I V) (P : (G.spanning (G.keptEdges H)).Painting C)
    (i : I) (fixed : H.opposite i = i)
    (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (card : Fintype.card C = d+2) (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ 2)
    (side : Side P (H.part i) bad N d a q) (np : 1/(n:ℝ) ≤ ρ/400)
    (low : ∀ x ∈ H.part i, (1-1/(n:ℝ))*d ≤ G.edgeTo (H.part i) x)
    (gap : (H.part i).card < d+2 → 2*ρ*d^2 < ((G.gaps (H.part i) (H.part i)).card:ℝ))
    (sparse : ∀ U : Finset V, U ⊆ H.part i → U.card ≤ d →
      ∑ x ∈ U, degreeTo G.underlying U x ≤ (1-50*b)*d*U.card) :
    ∃ f u : V → C, (∀ x ∈ H.part i, f x ∉ bad x) ∧
      (∀ x ∈ H.part i, ∀ y ∈ H.part i, G.underlying.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ H.part i, ¬P.hit (u x) x ∧ f x ≠ u x) ∧
      (∀ c, Even ((H.part i).filter fun x => c ∈ palette P f u x).card) ∧
      ∀ c, (loss P (H.part i) f u c:ℝ) ≤ q*d + limit N b := by
  obtain ⟨f,ok,proper,count,odd⟩ := ordinary_labels sc sz card reg mu side np low gap sparse
  have free (x) (hx : x ∈ H.part i) : ¬P.hit (f x) x := fun hit =>
    ok x hx (side.covers x hx _ hit)
  let _ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have size : (H.part i).card ≤ (N+2)*Fintype.card C := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (show d ≤ Fintype.card C by omega))
    exact_mod_cast side.upper
  obtain ⟨U,total,capU,even⟩ := Ordinary.cycle_plan _ _ size odd
    (ordinary_total G H P reg card i fixed f free)
  have col (c : C) : (P.coverage (H.part i) c:ℝ) +
      ((H.part i).filter fun x => f x = c).card ≤ q*d + uses N b :=
    add_le_add (side.column c) (count c)
  obtain ⟨u,valid,cnt⟩ := assign_unused P (H.part i) f U (k := N+5) total side.degree col
    ⟨U,fun _ => le_rfl,capU,by
      rw [← Nat.cast_sum,total,Nat.cast_add,Nat.cast_ofNat]
      exact (sc.room sz).2.trans side.lower⟩
  refine ⟨f,u,ok,proper,valid,fun c => ?_,fun c => ?_⟩
  · have bd := support_bound P (H.part i) f u free valid c
    rw [support_palette P _ _ _ free valid,cnt,Nat.sub_add_eq]
    rw [cnt] at bd
    exact even c (by omega)
  · have ub := (Nat.cast_le (α := ℝ)).mpr (capU c)
    unfold loss
    rw [cnt,Nat.cast_add,Nat.cast_add]
    push_cast at ub
    linarith only [col c,ub,(enough N b sz.bp sz.bs).2.1]

end
end MultiTotal.Typed
