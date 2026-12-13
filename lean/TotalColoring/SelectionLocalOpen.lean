import TotalColoring.SelectionProbabilityVertex
import TotalColoring.SelectionMoment

/-!
# Large numbers of open paths

The exponential moment of the number of open paths in a fixed family
factors over the independent path records. A calibrated table therefore
gives the open-path tail bound directly from a sum of path weights.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A : Type*}

open scoped Classical in
def Schedule.openCount (S : Schedule P A) (U : Finset P) (x : P → A) :=
  (U.filter (fun p => S.opened p (x p))).card

namespace Source

variable [Fintype P] [DecidableEq P] [Fintype A] (D : Source P A) (S : Schedule P A)

theorem product_avg (U : Finset P) (F : P → A → ℝ) :
    D.law.avg (fun x => ∏ p ∈ U, F p (x p)) =
      ∏ p ∈ U, ∑ a, D.atom p a * F p a := by
  let G (p : P) (a : A) := D.atom p a * (if p ∈ U then F p a else 1)
  calc
    _ = ∑ x : P → A, ∏ p, G p (x p) := by
      unfold Law.avg law
      dsimp only
      apply sum_congr rfl
      intro x _
      unfold G
      rw [prod_mul_distrib, prod_ite_mem, univ_inter]
    _ = ∏ p, ∑ a, G p a := (Fintype.prod_sum (κ := fun _ => A) G).symm
    _ = ∏ p, (if p ∈ U then ∑ a, D.atom p a * F p a else 1) := by
      apply prod_congr rfl
      intro p _
      by_cases hp : p ∈ U <;> simp [G, hp, D.total]
    _ = _ := by rw [prod_ite_mem, univ_inter]

theorem open_moment (U : Finset P) (h : ℝ) :
    D.law.avg (fun x => Real.exp (h * S.openCount U x)) ≤
      Real.exp ((Real.exp h - 1) * ∑ p ∈ U, D.openRate S p) := by
  classical
  let F (p : P) (a : A) := Real.exp (if S.opened p a then h else 0)
  have he : (fun x => Real.exp (h * S.openCount U x)) =
      (fun x => ∏ p ∈ U, F p (x p)) := by
    funext x
    unfold F Schedule.openCount
    rw [← Real.exp_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have one (p : P) : (∑ a, D.atom p a * F p a) ≤ Real.exp ((Real.exp h - 1) * D.openRate S p) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [openRate, mul_sum]
    conv_rhs => rhs; rw [← D.total p]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro a _
    by_cases ha : S.opened p a
    · simp only [F, ha, ite_true]
      exact le_of_eq (by ring)
    · simp [F, ha]
  rw [he, D.product_avg]
  clear he
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    rw [prod_insert hp, sum_insert hp, mul_add, Real.exp_add]
    exact mul_le_mul (one p) ih (prod_nonneg fun q _ =>
      sum_nonneg fun a _ => mul_nonneg (D.nonneg _ _) (Real.exp_pos _).le) (Real.exp_pos _).le

theorem open_tail (U : Finset P) {h m : ℝ} (hh : 0 ≤ h)
    (bound : ∑ p ∈ U, D.openRate S p ≤ m) (k : ℕ) :
    D.law.prob (fun x => k ≤ S.openCount U x) ≤
      Real.exp ((Real.exp h - 1) * m - h * k) := by
  have pos : 0 ≤ Real.exp h - 1 := by linarith only [Real.add_one_le_exp h, hh]
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  refine le_trans ?_ ((D.open_moment S U h).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound pos)))
  unfold Law.prob Law.avg
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  split
  · rename_i hle
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hh))
      (D.law.nonneg _ hx)
  · rw [zero_mul]
    exact mul_nonneg (D.law.nonneg _ hx) (Real.exp_pos _).le

end Source

namespace VacancyData

variable {V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R : ℕ} (D : VacancyData P V C R) {B : BitTable P R}

theorem open_tail (hB : D.process.recipe.calibrated B) (U : Finset P)
    {h m : ℝ} (hh : 0 ≤ h)
    (bound : D.budgetConstant * (∑ p ∈ U, D.weight p) / D.degree ≤ m) (k : ℕ) :
    B.source.law.prob (fun x => k ≤ D.schedule.openCount U x) ≤
      Real.exp ((Real.exp h - 1) * m - h * k) := by
  refine B.source.open_tail D.schedule U hh (le_trans ?_ bound) k
  rw [mul_sum, sum_div_const]
  apply sum_le_sum
  intro p _
  have h := D.trial_bounds hB (n := R) le_rfl p
  exact h.1.trans h.2

end VacancyData

end

end TotalColoring.Selection
