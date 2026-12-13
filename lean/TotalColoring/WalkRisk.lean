import TotalColoring.SimpleWalk

/-! At a jump, the previous vertices may be hit either by that jump or
by the next matching step. Symmetric matching weights let us bound the
sum of both risks without distinguishing actual steps from shortcuts. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    {M A : Matrix V V ℝ} {p : ℝ}

noncomputable def risk (M : Matrix V V ℝ) (B : Finset V) (x : V) :=
  ∑ y, (M x y - avoid M B x y)

theorem risk_nn (hm : Kernel M) (B : Finset V) (x : V) : 0 ≤ risk M B x := by
  apply sum_nonneg
  intro y _
  unfold avoid
  split
  · simpa using hm.nn x y
  · simp

theorem risk_total (hm : Kernel M) (B : Finset V) :
    ∑ x, risk M B x ≤ 2 * B.card := by
  let part (x y : V) := if x ∈ B then M x y else 0
  have side : (∑ x, ∑ y, part x y) ≤ (B.card : ℝ) := by
    calc
      _ ≤ ∑ x, if x ∈ B then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro x _
        by_cases hx : x ∈ B
        · simpa only [part, ite_eq_left hx] using hm.row x
        · simp [part, hx]
      _ = _ := by rw [sum_ite_mem, univ_inter]; simp
  have point (x y : V) : M x y - avoid M B x y ≤ part x y + part y x := by
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;>
      simp [avoid, part, hx, hy, hm.flip y x, hm.nn x y]
  refine (sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => point x y))).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => part y x)]
  linarith only [side]

theorem jump_risk (hm : Kernel M) (ha : Kernel A) (hp : 0 ≤ p) (cap : ∀ x y, A x y ≤ p)
    (B : Finset V) (z : V) {r : ℝ} (hr : 0 ≤ r) {f : V → ℝ}
    (loss : ∀ x, f x ≤ risk M B x + r) :
    (A *ᵥ f) z ≤ p * (2 * B.card) + r := by
  calc
    _ ≤ ∑ x, (p * risk M B x + A z x * r) := by
      apply sum_le_sum
      intro x _
      refine (mul_le_mul_of_nonneg_left (loss x) (ha.nn z x)).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (cap z x) (risk_nn hm B x)) le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (risk_total hm B) hp)
        (mul_le_of_le_one_left hr (ha.row z))

end TotalColoring.StoppedWalk
