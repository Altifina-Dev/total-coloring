import MultiPath.System

/-! Divide the level, loss and endpoint cap by the degree.
The products involving the time horizon are bounded before this
division, so the resulting tests do not depend on graph order. -/

namespace MultiTotal.Walk

variable {γ H τ T a n q β σ v d : ℝ} {m : ℕ}

theorem stop_budget (gp : 0 < γ) (dp : 0 < d) (vp : 0 < v) (qp : 0 < q)
    (time : σ * m ≤ H) (low : 10 * σ * (100 / γ) ≤ v * τ)
    (cap : 10 * H * q * (100 / γ) ≤ τ) :
    let p := 100 / (γ * d)
    5 * (σ * p + v/d * σ * m * (q*d) * p) ≤ 4 * (v/d) * (τ/4) := by
  dsimp only
  have cmp := mul_le_mul_of_nonneg_right time
    (by positivity : 0 ≤ 10 * q * (100/γ))
  have s : 10 * σ * m * q * (100/γ) ≤ τ := by linarith only [cmp,cap]
  have pre : 5 * (σ * (100/γ) + v * σ * m * q * (100/γ)) ≤ v * τ := by
    linarith only [low,mul_le_mul_of_nonneg_left s vp.le]
  calc
    _ = 5 * (σ * (100/γ) + v * σ * m * q * (100/γ)) / d := by
      field_simp
    _ ≤ v * τ / d := div_le_div_of_nonneg_right pre dp.le
    _ = _ := by ring

theorem stop_level (dp : 0 < d) (np : 0 < n) (ap : 0 < a) (bp : 0 < β) :
    let v := (a * (β/2))^2 / (8 * n)
    n * d * (4 * (v/d)) < (a / d * (β * d / 2)) ^ 2 := by
  dsimp only
  calc
    _ = (a * (β/2))^2 / 2 := by
      field_simp
      all_goals ring
    _ < (a * (β/2))^2 := half_lt_self (by positivity)
    _ = _ := by field_simp

theorem stop_base (dp : 0 < d) (ap : 0 < a)
    (time : σ * m ≤ H) (cap : 10 * H * a ≤ T) :
    5 * σ * m * (2 * (a / d)) ≤ T / d := by
  calc
    _ = (10 * (σ * m) * a) / d := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left time (by norm_num : (0:ℝ) ≤ 10))
        ap.le).trans cap) dp.le

end MultiTotal.Walk
