import TotalColoring.SwitchDiscrepancy
import TotalColoring.SwitchOldSum
import TotalColoring.SwitchNewSum
import TotalColoring.SwitchColorSum

/-! A selected path can change the discrepancy of a core only at
its last vertex. Both the individual change and the sum of absolute
changes are bounded by counts of terminal vertices. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {n : ℕ} {T τ : ℝ} {D : System C S n T τ}
    {H : Transfers V C} {A : Classes G C} {K : Trial V C n → Prop}
    (F : D.Pack H K) (R : D.Realization H A)

variable [Fintype C] [DecidableEq C] (U W : Finset V)

structure BalancedSteps (D : System C S n T τ) (H : Transfers V C)
    (A : Classes G C) (U W : Finset V) : Prop where
  out : Disjoint S (U ∪ W)
  old : ∀ c x y, 0 < D.M c x y → ¬ A.edge c x y →
    x ∉ H.used c → y ∉ H.used c → sign U W x + sign U W y = 0
  new : ∀ c x y, 0 < damped (D.R c) (D.K c) D.σ D.t x y →
    ¬G.Adj x y → sign U W x + sign U W y = 0

variable (bal : BalancedSteps D H A U W)

include bal in
omit [Fintype C] [DecidableEq C] in
theorem Pack.contribution (p : Trial V C n) (hp : K p) :
    (∑ x ∈ visits p, if (F.switched R).free p.1 x then sign U W x else 0) -
      (∑ x ∈ visits p, if A.free p.1 x then sign U W x else 0) = sign U W p.2.2.1 := by
  have real := (D.covered p (F.allowed p hp).2.ne').1
  rw [F.new_sum R _ bal.new hp, F.old_sum R _ bal.old hp,
    sign_outside U W _ (disjoint_left.mp bal.out real), zero_add, sub_zero]

include bal

theorem Pack.discrepancy_total :
    (∑ c, |(F.switched R).discrepancy U W c - A.discrepancy U W c|) ≤
      ((univ.filter fun p => K p ∧ p.2.2.1 ∈ U ∪ W).card : ℝ) := by
  simp_rw [Classes.signed]
  exact F.abs_color_sum R (sign U W) (F.contribution R U W bal) _
    (fun x _ => sign_small U W x) (sign_outside U W)

theorem Pack.discrepancy_one (c : C) :
    |(F.switched R).discrepancy U W c - A.discrepancy U W c| ≤
      (((testsAt n c (endsIn (U ∪ W))).filter K).card : ℝ) := by
  rw [Classes.signed, Classes.signed, F.color_sum R _ (F.contribution R U W bal)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq (s : Finset (Trial V C n)) : (s.card : ℝ) = ∑ _p ∈ s, (1 : ℝ) := by simp
  rw [eq, testsAt, sum_filter, sum_filter]
  apply sum_le_sum
  intro p _
  by_cases endpt : p.2.2.1 ∈ U ∪ W
  · by_cases hc : p.1 = c
    · by_cases hp : K p
      · simpa [usesTest, endsIn, hc, hp, endpt] using sign_small U W p.2.2.1
      · simp [hp]
    · simp [hc]
  · simp [usesTest, endsIn, endpt, sign_outside U W _ endpt]

end
end TotalColoring.Oriented.System
