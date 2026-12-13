import TotalColoring.WalkRisk
import TotalColoring.CleanWalk

/-! Section 7. A jump and the following matching step can each lose
one row deficit. The exceptional cost at missed vertices is charged
only to actual jumps. The risk estimate handles both newly visited
vertices at once, including shortcut matching steps. -/

namespace TotalColoring.StoppedWalk.JumpData

open Finset Matrix

variable {V : Type*} [Fintype V] {M R K : Matrix V V ℝ} {S : Finset V}
    {σ t δ b p : ℝ} {good : V → Prop} (h : JumpData S M R K good σ t δ b p)

include h

theorem pair_step (x : V) :
    1 - (2 * δ + b * p) ≤ ∑ z, (R + K) x z * ∑ w, M z w := by
  classical
  obtain ⟨T, size, away⟩ := h.few x
  have cost : (∑ z, if z ∈ T then p else 0) ≤ b * p := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right size h.cap_nn
  have lower : 1 - δ ≤ ∑ z, (R + K) x z := by
    simp only [Matrix.add_apply, sum_add_distrib]
    exact h.lower x
  have step : (∑ z, (R + K) x z) * (1 - δ) ≤ (∑ z, (R + K) x z * ∑ w, M z w) +
      ∑ z, if z ∈ T then p else 0 := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases hz : good z
    · refine (mul_le_mul_of_nonneg_left (h.match_ge z hz) (h.original.nn x z)).trans ?_
      apply le_add_of_nonneg_right
      split
      · exact h.cap_nn
      · exact le_rfl
    have flip : K x z = K z x := congrArg (fun A : Matrix V V ℝ => A z x) h.short_sym
    rw [Matrix.add_apply, flip, h.no_short z (h.missed z hz) x, add_zero]
    split
    · have nn : 0 ≤ R x z * ∑ w, M z w :=
        mul_nonneg (h.real_nn _ _) (sum_nonneg fun w _ => h.match_nn z w)
      exact (mul_le_of_le_one_right (h.real_nn _ _) (sub_le_self 1 h.deficit)).trans
        ((h.cap x z).trans (le_add_of_nonneg_left nn))
    · next off => simp [away z hz off]
  linarith only [lower, step, cost, mul_le_of_le_one_right h.deficit (h.original.row x)]

variable [DecidableEq V]

theorem pair_step_avoid (cap : ∀ x y, (R + K) x y ≤ p) (B : Finset V) (x : V)
    {r : ℝ} (rn : 0 ≤ r) {f : V → V → ℝ} (lower : ∀ z w, 1 - r ≤ f z w) :
    1 - (2 * δ + b * p) - (p * (2 * B.card) + r) ≤
      ∑ z, (R + K) x z * ∑ w, avoid M B z w * f z w := by
  have drop (z : V) : (∑ w, M z w) - (∑ w, avoid M B z w * f z w) ≤ risk M B z + r := by
    have total : ∑ w, avoid M B z w ≤ 1 :=
      (sum_le_sum fun w _ => avoid_le h.matching B z w).trans (h.match_le z)
    have cost : (∑ w, avoid M B z w) * (1 - r) ≤ ∑ w, avoid M B z w * f z w := by
      rw [sum_mul]
      exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (lower z w)
        (avoid_nonneg h.matching B z w)
    rw [risk, sum_sub_distrib]
    linarith only [cost, mul_le_of_le_one_left rn total]
  have loss := jump_risk h.matching h.original h.cap_nn cap B x rn drop
  rw [mulVec, dotProduct] at loss
  simp only [mul_sub, sum_sub_distrib] at loss
  linarith only [loss, h.pair_step x]

end TotalColoring.StoppedWalk.JumpData
