import MultiStep.Boundary

/-!
## A common deficit and entry bound for the two steps

The live row estimate uses the actual loss of reserved degree. For a
paired core the two denominators are the larger residual mass and
the larger number of free vertices. Each has a separate lower bound.
-/

namespace MultiTotal.Walk.BoundaryScale

variable {d N γ η u t l : ℝ} (sc : BoundaryScale d N γ η u)

include sc

private theorem denom_pos (tp : 0 < t) : 0 < t * γ ^ 2 * d :=
  mul_pos (mul_pos tp (pow_pos sc.gp _)) sc.dp

theorem live_lower {r : ℝ} (tp : 0 < t) (tl : t ≤ 1) (ll : 1 ≤ l)
    (hr : u - (1 + 64 * l / (t * γ)) ≤ r) :
    1 - 400 * l / (t * γ ^ 2 * d) ≤ r / u := by
  have lp := zero_lt_one.trans_le ll
  have tg := mul_pos tp sc.gp
  have le : t * γ ≤ l := (mul_le_of_le_one_left sc.gp.le tl).trans (sc.gl.trans ll)
  have pay : 1 + 64 * l / (t * γ) ≤ 400 * l / (t * γ ^ 2 * d) * u := by
    have eq : 1 + 64 * l / (t * γ) = (t * γ + 64 * l) / (t * γ) := by
      rw [add_div, div_self tg.ne']
    rw [eq, div_mul_eq_mul_div, div_le_div_iff₀ tg (sc.denom_pos tp)]
    have a := mul_le_mul_of_nonneg_right le (sc.denom_pos tp).le
    have b := mul_le_mul_of_nonneg_left sc.lower (mul_pos lp tg).le
    have c := mul_pos lp (sc.denom_pos tp)
    linarith only [a, b, c]
  rw [le_div_iff₀ sc.up, sub_mul, one_mul]
  exact (sub_le_sub_left pay u).trans hr

theorem reserve_loss {w : ℝ} (tp : 0 < t) (room : (N + 2) * t * γ ≤ l)
    (hw : 0.49 * d / 3 ≤ w) :
    61 * (N + 2) / γ ≤ 400 * l / (t * γ ^ 2 * d) * w := by
  have lp : 0 < l :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith only [sc.nn]) tp) sc.gp) room
  rw [div_mul_eq_mul_div, div_le_div_iff₀ sc.gp (sc.denom_pos tp)]
  have a := mul_le_mul_of_nonneg_right room (mul_pos sc.gp sc.dp).le
  have b := mul_le_mul_of_nonneg_left hw (mul_pos lp sc.gp).le
  have c := mul_pos (mul_pos lp sc.gp) sc.dp
  linarith only [a, b, c]

theorem match_loss {w : ℝ} (tp : 0 < t) (tl : t ≤ 1) (ll : 1 ≤ l)
    (hw : 0.49 * d / 2 ≤ w) :
    2 ≤ 400 * l / (t * γ ^ 2 * d) * w := by
  have lp := zero_lt_one.trans_le ll
  have le : t * γ ^ 2 ≤ l := by
    rw [sq, ← mul_assoc]
    exact (mul_le_of_le_one_right (mul_pos tp sc.gp).le sc.gl).trans
      ((mul_le_of_le_one_left sc.gp.le tl).trans (sc.gl.trans ll))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sc.denom_pos tp)]
  have a := mul_le_mul_of_nonneg_right le sc.dp.le
  have b := mul_le_mul_of_nonneg_left hw lp.le
  linarith only [a, b, mul_pos lp sc.dp]

theorem step_cap {m : ℝ} (hm : 0.49 * d ≤ m) :
    2 / u + 3 / m ≤ 100 / (γ * d) := by
  have mp : 0 < m := lt_of_lt_of_le (mul_pos (by norm_num) sc.dp) hm
  have a : 2 / u ≤ 10 / (γ * d) := by
    rw [div_le_div_iff₀ sc.up (mul_pos sc.gp sc.dp)]
    linarith only [sc.lower]
  have b : 3 / m ≤ 90 / (γ * d) := by
    rw [div_le_div_iff₀ mp (mul_pos sc.gp sc.dp)]
    linarith only [mul_le_of_le_one_left sc.dp.le sc.gl, hm, sc.dp]
  exact (add_le_add a b).trans_eq (by rw [← add_div]; norm_num)

end MultiTotal.Walk.BoundaryScale
