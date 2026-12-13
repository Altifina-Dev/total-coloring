import TotalColoring.ContactDeletion
import TotalColoring.ContactMoments

/-! Section 8. Small contact loads are measured before any deletions.
For these loads each path tests only its own selection. The two
end steps of the resampling walk therefore have singleton masks. -/

namespace TotalColoring.Selection

open Finset
open scoped Classical

theorem Law.upper_moment {Ω : Type} (μ : Law Ω) (X : Ω → ℝ) (k : ℕ) {t err : ℝ} (ht : 0 < t)
    (bound : μ.avg (fun x => |X x - μ.avg X| ^ (2 * k)) ≤ err * t ^ (2 * k)) :
    μ.prob (fun x => μ.avg X + t ≤ X x) ≤ err := by
  apply le_of_mul_le_mul_right _ (pow_pos ht (2 * k))
  refine le_trans ?_ bound
  unfold Law.prob
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg x hx)
    apply pow_le_pow_left₀ ht.le
    linarith only [h, le_abs_self (X x - μ.avg X)]
  · rw [zero_mul]
    exact mul_nonneg (μ.nonneg x hx) (pow_nonneg (abs_nonneg _) _)

namespace ContactData

variable {P V C S Z : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [DecidableEq C]
    [Fintype C] {R : ℕ} (D : ContactData P V C S) (W : VacancyData P Z C R)
    (c : C) (s : S) {B : BitTable P R} {m err : ℝ}

theorem load_mean (hB : W.process.recipe.calibrated B) {r : ℝ}
    (mass : ∑ p, D.charge c s r p * W.weight p ≤ m) :
    B.source.law.avg (D.load (fun p x => W.schedule.selected R x p) c s r) ≤
      (∑ i, W.sigma i) / W.degree * m := by
  have eq : B.source.law.avg (D.load (fun p x => W.schedule.selected R x p) c s r) =
      ∑ p, D.charge c s r p * W.selectedRate B p := by
    unfold Law.avg load VacancyData.selectedRate Law.prob
    simp only [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [mul_comm]
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass
    (div_nonneg (sum_nonneg fun i _ => (W.inc i).1) W.positive.le))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [mul_left_comm ((∑ i, W.sigma i) / W.degree)]
  exact mul_le_mul_of_nonneg_left (W.selected_upper hB p) (D.charge_nonneg c s r p)

theorem small_tail (hB : W.process.recipe.calibrated B) (ht : 0 ≤ D.t) (small : 2 * D.t ≤ 1)
    (mass : ∑ p, D.charge c s D.t p * W.weight p ≤ m)
    (pos : 0 < D.ν) (mean : (∑ i, W.sigma i) / W.degree * m ≤ D.ν / 4)
    (k : ℕ) (price : W.contactPrice (2 * D.t) (2 * W.budgetConstant / W.degree * m) 2 k ≤
      err * (D.ν / 4) ^ (2 * k)) :
    B.source.law.prob (fun x => D.ν / 2 <
      D.load (fun p y => W.schedule.selected R y p) c s D.t x) ≤ err := by
  let K (p : P) (x : Run P R) := W.schedule.selected R x p
  let mask (p : P) : Finset P := {p}
  let w := D.charge c s D.t
  let u := 2 * W.budgetConstant / W.degree
  have pair (p : P) : B.source.pairRate W.schedule p ≤ u * W.weight p := by
    simpa only [sum_singleton, u] using W.pair_charge hB {p}
  have cap : u ≤ 2 := (div_le_iff₀ W.positive).mpr
    (mul_le_mul_of_nonneg_left W.degree_trial (by norm_num))
  have budget (p : P) : ∑ q ∈ mask p, B.source.pairRate W.schedule q ≤ 2 := by
    rw [show mask p = {p} from rfl, sum_singleton]
    exact (pair p).trans ((mul_le_mul cap (W.weights p).2 (W.weights p).1
      (by norm_num)).trans_eq (mul_one _))
  have roots : ∑ p, w p * B.source.pairRate W.schedule p ≤ u * m := by
    have hu := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) W.budget_nn) W.positive.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mass hu)
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [mul_left_comm (2 * W.budgetConstant / W.degree)]
    exact mul_le_mul_of_nonneg_left (pair p) (D.charge_nonneg c s D.t p)
  have rule : W.FinalRule K mask := fun p _ _ agree => agree p (mem_singleton_self _)
  have moment := W.weighted_moment K w mask hB (fun _ _ h => h) rule
    (fun q p => by simp only [mask, mem_singleton, eq_comm])
    ⟨by positivity, small⟩ (fun p => ⟨D.charge_nonneg c s D.t p, D.charge_le c s ht p⟩)
    (by norm_num) budget roots k
  have avg : B.source.law.avg (D.load K c s D.t) ≤ D.ν / 4 :=
    (D.load_mean W c s hB mass).trans mean
  refine le_trans (B.source.law.prob_mono ?_) (B.source.law.upper_moment
    (D.load K c s D.t) k (by positivity : 0 < D.ν / 4) (moment.trans price))
  intro x hx
  change D.ν / 2 < D.load K c s D.t x at hx
  linarith only [avg, hx]

end ContactData
end TotalColoring.Selection
