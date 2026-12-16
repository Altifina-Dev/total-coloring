import MultiStep.Pair

/-! Row losses and pointwise bounds in Proposition 14.7. The
ordinary reserve uses distinct pairs, so its diagonal terms
contribute to the row deficit. -/

namespace MultiTotal.Shortcut

theorem ordinary_row {w t δ : ℝ} (pos : 0 < w) (room : 1 ≤ δ*w)
    (nn : 0 ≤ t) (top : t ≤ 1) :
    1-δ ≤ 1-t + t*(w-t)/w ∧ 1-t + t*(w-t)/w ≤ 1 := by
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ pos]
    nlinarith only [room,mul_le_of_le_one_left nn top,top]
  · rw [← le_sub_iff_add_le',div_le_iff₀ pos]
    nlinarith only [sq_nonneg t]

theorem weight {x y m w : ℝ} (xl : 0.999 ≤ x) (xu : x ≤ 1)
    (yl : 0.999 ≤ y) (yu : y ≤ 1) (p : 0 < m)
    (lo : 0.999*m ≤ w) (hi : w ≤ m) :
    0.99 ≤ m*(x*y/w) ∧ x*y/w ≤ 1/(0.999*m) := by
  have wp : 0 < w := lt_of_lt_of_le (by positivity) lo
  have ll : (0.999:ℝ)*0.999 ≤ x*y :=
    mul_le_mul xl yl (by norm_num) (by linarith only [xl])
  have hh : x*y ≤ 1 :=
    (mul_le_of_le_one_left (by linarith only [yl] : 0 ≤ y) xu).trans yu
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ wp]
    linarith only [hi,p,mul_le_mul_of_nonneg_left ll p.le]
  · rw [div_le_div_iff₀ wp (by positivity)]
    linarith only [lo,mul_le_mul_of_nonneg_right hh p.le]

theorem point {m d γ u μ : ℝ} (dp : 0 < d) (gp : 0 < γ) (gl : γ ≤ 1)
    (mp : 0 < μ) (base : γ*d/5 ≤ u) (size : 8*(1/(10*μ))*d ≤ m) :
    μ/u + 1/(0.999*m) ≤ 100*μ/(γ*d) := by
  have pos : 0 < m := lt_of_lt_of_le (by positivity) size
  have up : 0 < u := lt_of_lt_of_le (by positivity) base
  have l : μ/u ≤ 5*μ/(γ*d) := by
    rw [div_le_div_iff₀ up (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left base mp.le]
  have r : 1/(0.999*m) ≤ 95*μ/(γ*d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at size
    linarith only [dp,size,mul_le_of_le_one_left dp.le gl]
  exact (add_le_add l r).trans_eq (by ring)

theorem loss {m w d l₀ L : ℝ} (dp : 0 < d) (lp : 0 < l₀) (big : 1 ≤ L)
    (size : 8*l₀*d ≤ m) (lo : 0.999*m ≤ w) :
    1 ≤ (1/(7*l₀*d))*w ∧ L ≤ L/(2*l₀*d)*w := by
  have p := mul_pos lp dp
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [lo,size,p]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have low : 2*l₀*d ≤ w := by linarith only [lo,size,p]
    exact mul_le_mul_of_nonneg_left low (by linarith only [big])

end MultiTotal.Shortcut
