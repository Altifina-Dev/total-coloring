import TotalColoring.Damping

/-! Section 7. Kept mass on the original vertices and in a bipartite core. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] {S : Finset V} {M R K : Matrix V V ℝ}
    {good : V → Prop} {σ t δ b p : ℝ}

/-- The two indices correspond to the start and the last physical vertex. -/
noncomputable def flow (S : Finset V) (M R K : Matrix V V ℝ) (σ t : ℝ)
    (n : ℕ) (x y : V) : ℝ :=
  kept M (damped R K σ t) n x y * rate S R σ t y

namespace JumpData

variable (h : JumpData S M R K good σ t δ b p)

include h

theorem flow_nonneg (n : ℕ) (x y : V) : 0 ≤ flow S M R K σ t n x y :=
  mul_nonneg (h.estimates.toLaw.kept_nonneg n x y) (h.estimates.stop_nonneg y)

theorem flow_sum (n : ℕ) (x : V) :
    ∑ y, flow S M R K σ t n x y ≤ 1 :=
  h.estimates.toLaw.kept_mass n x

theorem flow_lower (n : ℕ) {x : V} (hx : good x) :
    1 - 2 * σ - (1 - σ * t) ^ (n + 2) - (n + 2 : ℝ) * (2 * δ + b * p) ≤
      ∑ y, flow S M R K σ t n x y :=
  h.estimates.kept_lower n hx

theorem symmetric_on (n : ℕ) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    flow S M R K σ t n x y = flow S M R K σ t n y x := by
  classical
  have flip := congrArg (fun B : Matrix V V ℝ => B y x)
    (kept_symmetric M (damped R K σ t) h.match_sym h.jump_sym n)
  simp only [Matrix.transpose_apply] at flip
  simp only [flow, rate, ite_eq_left hx, ite_eq_left hy, flip]

theorem inflow (n : ℕ) {y : V} (hy : y ∉ S) :
    ∑ x ∈ S, flow S M R K σ t n x y ≤ t + ∑ z, R y z := by
  classical
  have same (x : V) (hx : x ∈ S) : rate S R σ t x = σ := by simp [rate, hx]
  refine (h.estimates.toLaw.column h.match_sym h.jump_sym n S h.stop_pos same y).trans ?_
  rw [rate, ite_eq_right hy, mul_div_cancel_left₀ _ h.stop_pos.ne']
  exact add_le_add_right (mul_le_of_le_one_left (sum_nonneg fun z _ => h.real_nn y z)
    (sub_le_self 1 h.factor_nn)) t

theorem core_inflow (n : ℕ) (T : Finset V) (away : Disjoint T S) {m η d : ℝ}
    (size : (T.card : ℝ) ≤ 2 * m)
    (weight : ∑ y ∈ T, ∑ z, R y z ≤ 4 * η * d)
    (scale : 4 * η * d ≤ t * m) :
    ∑ x ∈ S, ∑ y ∈ T, flow S M R K σ t n x y ≤ 3 * t * m := by
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ T, (t + ∑ z, R y z) :=
      sum_le_sum fun y hy => h.inflow n (disjoint_left.mp away hy)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right size h.factor_nn, weight, scale]

end JumpData

end TotalColoring.StoppedWalk
