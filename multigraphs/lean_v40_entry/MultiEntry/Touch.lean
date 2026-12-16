import MultiEntry.Pair
import MultiEntry.Point
import MultiPrepare.Outcome

/-! A common description of the preparation in the two parity cases.
The incidence loss on restriction is charged at the same vertex as
the initial insertion. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

open Layers Prepare

variable [Fintype E] [DecidableEq E] [DecidableEq V]
    {W : Finset V} {s d : ℕ}

structure Touch (G : Graph V E) (D : Finset E) (W : Finset V) (s d : ℕ) : Prop where
  positive : 0 < d
  le : d ≤ s
  near : s ≤ d+1
  bound : ∀ x, G.deg x ≤ s
  edits : ∀ x, (G.star D x).card + (if x ∈ W then 2 else 0) ≤ 4

omit [DecidableEq E] in
theorem touch_even (G : Graph V E) (dp : 0 < d) (degree : ∀ x, G.deg x ≤ d) :
    Touch G ∅ ∅ d d := by
  refine ⟨dp,le_rfl,by omega,degree,?_⟩
  simp [Graph.star]

variable {cell : V → Option J} {M D' F' : Finset E}
    {X R : Finset V} {Z : Finset (Finset V)} {N μ : ℕ}

theorem touch_odd (h : Repair G R cell M X Z N μ s D' F' W)
    (big : 2 ≤ s) (degree : ∀ x, G.deg x ≤ s) :
    Touch G (M ∪ D' ∪ F') W s (s-1) := by
  refine ⟨by omega,by omega,by omega,degree,?_⟩
  intro x
  by_cases hx : x ∈ R
  · rw [h.regular x hx]
    split <;> decide
  · have no : x ∉ W := fun hw => hx (mem_sdiff.mp (h.second.sub hw)).1
    rw [ite_eq_right no,add_zero]
    exact h.rep x hx

end
end MultiTotal.Entry
