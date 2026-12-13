import TotalColoring.BalancePart
import TotalColoring.BalanceSignalsData

/-! Intervals for many disjoint pairs, with one sign per trail. -/

namespace TotalColoring.Kempe.Doubles

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} {G : SimpleGraph V} {A : Classes G C}
    {fine coarse : Finset (Finset V)} {flip : V → Prop} {pair : C ≃ I × Bool}
    (D : Doubles A fine coarse flip pair) (f : D.Signal → Bool)

theorem used_altered (i : I) (b : Bool) :
    used (D.altered f) (pair.symm (i,b)) =
      exchange (used A (pair.symm (i,b))) (used A (pair.symm (i,!b)))
        (fun x => D.choice f i x = true) := by
  funext x
  change used A ((action pair (D.choice f) x).symm (pair.symm (i,b))) x = _
  simp only [action, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, exchange]
  by_cases h : D.choice f i x = true
  · rw [ite_eq_left h, h]
    cases b <;> rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr h]
    cases b <;> rfl

theorem same (i : I) {x y : V} (h : (D i).outer.R x y) :
    D.choice f i x = true ↔ D.choice f i y = true := by
  unfold choice
  rw [D.signal_eq (Or.inr (Or.inr h) : (D.graph i).Adj x y)]

variable (grp : Grouping fine coarse flip)

include grp

theorem count_interval {S : Finset V} (hs : S ∈ fine) (c : C) :
    ∃ a b, min (count A S a) (count A S b) ≤ count (D.altered f) S c ∧
      count (D.altered f) S c ≤ max (count A S a) (count A S b) := by
  obtain ⟨⟨i,b⟩, rfl⟩ := pair.symm.surjective c
  have within := (D i).count_between grp _ (D.same f i)
    (D.used_altered f i false) (D.used_altered f i true) S hs
  exact ⟨pair.symm (i,false), pair.symm (i,true), by cases b; exact within.1; exact within.2⟩

theorem score_interval {S : Finset V} (hs : S ∈ coarse) (c : C) :
    ∃ a b, min (score A flip S a) (score A flip S b) ≤ score (D.altered f) flip S c ∧
      score (D.altered f) flip S c ≤ max (score A flip S a) (score A flip S b) := by
  obtain ⟨⟨i,b⟩, rfl⟩ := pair.symm.surjective c
  have within := (D i).score_between grp _ (D.same f i)
    (D.used_altered f i false) (D.used_altered f i true) S hs
  exact ⟨pair.symm (i,false), pair.symm (i,true), by cases b; exact within.1; exact within.2⟩

end
end TotalColoring.Kempe.Doubles
