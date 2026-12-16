import MultiEntry.Pair
import MultiEntry.Cost
import MultiEntry.Change
import MultiPrepare.Outcome
import MultiCopies.Join

/-! The two matchings and the additional deletion choices are
copied together. Only the sampled partners acquire a new name. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

variable [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

open Layers Prepare TotalColoring.EvenHost

variable [DecidableEq J] {cell : V → Option J} {M D' F' : Finset E}
    {X W : Finset V} {Z : Finset (Finset V)} {c : ℝ}

def fee (μ d : ℕ) (η c : ℝ) :=
  c + 40*μ*error d + 3*(11*μ*η*d)

theorem pair_edit (lay : T.Layout Y L η θ) (whole : T.A = univ)
    (en : 0 ≤ η) (eq : ∀ x, x ∉ P.W → P.cell x = cell x)
    (bound : ∀ i, (((T.layer T.A T.D).B i).card:ℝ) ≤ c)
    (h : Repair G (P.X ∪ P.W) cell M X Z N T.μ T.D D' F' W)
    (idx : V → Option (Fin p)) :
    Edit (enlarge T (pair V) idx) (active Bool (univ \ (M ∪ D' ∪ F')) W)
      (active Bool (M ∪ D' ∪ F') W) (fee T.μ T.D η c) := by
  let Q := M ∪ D' ∪ F'
  have step (k : Bool) (x : V) (hx : x ∈ P.X ∪ P.W) :
      ((G.star Q x).card:ℝ) + ((pair V).star W (k,x)).card ≤ 3 := by
    unfold Q
    rw [pair_star,h.regular x hx]
    split <;> norm_num
  have off (k : Bool) (x : V) (nx : x ∉ P.X) (nw : x ∉ P.W) :
      ((pair V).star W (k,x)).card = 0 := by
    have no : x ∉ W := fun hw => (mem_union.mp (mem_sdiff.mp (h.second.sub hw)).1).elim nx nw
    simp only [pair_star,no,ite_false]
  have reps (i : J) (S : Finset V) (out : ∀ x ∈ S, x ∉ P.X ∪ P.W)
      (loc : ∀ x ∈ S, P.cell x = some i) :
      (∑ x ∈ S, ((G.star Q x).card:ℝ)) ≤ c + 40*T.μ*error T.D := by
    have nw (x) (hx : x ∈ S) : x ∉ P.W := fun hw => out x hx (mem_union_right _ hw)
    have sub : S ⊆ (T.layer T.A T.D).B i :=
      fun x hx => (T.mem_B i x).mpr ⟨nw x hx,loc x hx⟩
    exact (h.core i S out (fun x hx => (eq x (nw x hx)).symm.trans (loc x hx))).trans
      (add_le_add ((Nat.cast_le.mpr (card_le_card sub)).trans (bound i)) le_rfl)
  have old : (enlarge T (pair V) idx).A = copies Bool V (univ : Finset E) :=
    congrArg (copies Bool V) whole
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨k,x⟩ hx
    simp only [plan_X,plan_W] at hx
    have original := lay.regular x (mem_union.mpr hx)
    rw [whole] at original
    exact pair_degree G Q W x original (h.regular x (mem_union.mpr hx)) k
  · rw [old]
    exact pair_removed Q W
  · rw [old]
    exact pair_added Q W
  · rintro ⟨k,x⟩
    rw [active_degree,Nat.cast_add]
    by_cases hx : x ∈ P.X ∪ P.W
    · exact (step k x hx).trans (by norm_num)
    have nx : x ∉ P.X := fun hx' => hx (mem_union_left _ hx')
    have nw : x ∉ P.W := fun hx' => hx (mem_union_right _ hx')
    rw [off k x nx nw,Nat.cast_zero,add_zero]
    exact_mod_cast h.rep x hx
  · exact cell_cost P Q (pair V) W (fun _ => False) (artLab idx) off
      (fun k x hw => step k x (mem_union_right _ hw)) reps (high_bound T lay en)

end
end MultiTotal.Entry
