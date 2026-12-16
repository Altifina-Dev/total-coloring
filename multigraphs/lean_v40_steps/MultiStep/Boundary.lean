import MultiWalk.Actual

/-!
## Boundary mass in a paired core

Each retained boundary incidence has weight 1 / u. The discrepancy at
a vertex is at most six before normalization. On the two sides the
main terms differ by γ d s / 4. We compare this with u s before dividing
by u, so rounding the reserve degree costs at most 3 |s|.
-/

namespace MultiTotal.Walk

open Finset

structure BoundaryScale (d N γ η u : ℝ) : Prop where
  dp : 0 < d
  nn : 0 ≤ N
  gp : 0 < γ
  gl : γ ≤ 1
  en : 0 ≤ η
  tiny : 13 * η ≤ 1
  close : |u - γ / 4 * d| ≤ 3
  large : 500000 ≤ γ * d
  room : 40 * (N + 2) ≤ γ * η * d

namespace BoundaryScale

variable {V : Type} {d N γ η u : ℝ} (sc : BoundaryScale d N γ η u)

private theorem discrepancy (S : Finset V) {a r : V → ℝ}
    (split : ∀ x ∈ S, |r x - γ / 4 * a x| ≤ 6) :
    |(∑ x ∈ S, r x) - γ / 4 * (∑ x ∈ S, a x)| ≤ 6 * S.card := by
  have lo := sum_le_sum (s := S) fun x hx => (abs_le.mp (split x hx)).1
  have hi := sum_le_sum (s := S) fun x hx => (abs_le.mp (split x hx)).2
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at lo hi
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

include sc

theorem lower : γ * d / 5 ≤ u := by
  linarith only [sc.large, (abs_le.mp sc.close).1]

theorem up : 0 < u :=
  lt_of_lt_of_le (div_pos (mul_pos sc.gp sc.dp) (by norm_num)) sc.lower

theorem ratio (below : u ≤ γ / 4 * d) :
    1 ≤ γ / 4 * d / u ∧ γ / 4 * d / u ≤ 1 + 13 / (γ * d) := by
  constructor
  · rw [le_div_iff₀ sc.up, one_mul]
    exact below
  rw [div_le_iff₀ sc.up, add_mul, one_mul, ← sub_le_iff_le_add',
    div_mul_eq_mul_div (13 : ℝ), le_div_iff₀ (mul_pos sc.gp sc.dp)]
  have e := mul_le_mul_of_nonneg_right (abs_le.mp sc.close).1 (mul_pos sc.gp sc.dp).le
  linarith only [e, sc.large, (abs_le.mp sc.close).1]

theorem point {r a : ℝ} (split : |r - γ / 4 * a| ≤ 6) (cap : a ≤ 0.0001 * d + 1) :
    r / u ≤ 0.0002 := by
  rw [div_le_iff₀ sc.up]
  have bd := mul_le_mul_of_nonneg_left cap (div_nonneg sc.gp.le (by norm_num : (0 : ℝ) ≤ 4))
  linarith only [(abs_le.mp split).2, bd, sc.gl, sc.large, sc.lower]

variable {r a : V → ℝ}

theorem total (S : Finset V) (split : ∀ x ∈ S, |r x - γ / 4 * a x| ≤ 6)
    (size : (S.card : ℝ) ≤ (N + 2) * d) (bound : (∑ x ∈ S, a x) ≤ η * d ^ 2) :
    (∑ x ∈ S, r x / u) ≤ 2 * η * d := by
  rw [← sum_div, div_le_iff₀ sc.up]
  have bd := mul_le_mul_of_nonneg_left bound (div_nonneg sc.gp.le (by norm_num : (0 : ℝ) ≤ 4))
  have mass := mul_le_mul_of_nonneg_left sc.lower (mul_nonneg sc.en sc.dp.le)
  have room := mul_le_mul_of_nonneg_right sc.room sc.dp.le
  linarith only [(abs_le.mp (discrepancy S split)).2, bd, size, mass, room]

theorem gap (A B : Finset V) {s : ℝ}
    (splitA : ∀ x ∈ A, |r x - γ / 4 * a x| ≤ 6)
    (splitB : ∀ x ∈ B, |r x - γ / 4 * a x| ≤ 6)
    (sizeA : (A.card : ℝ) ≤ (N + 2) * d) (sizeB : (B.card : ℝ) ≤ (N + 2) * d)
    (balance : (∑ x ∈ A, a x) - (∑ x ∈ B, a x) = d * s) (small : |s| ≤ η * d) :
    |(∑ x ∈ A, r x / u) - (∑ x ∈ B, r x / u) - s| ≤ 61 * (N + 2) / γ := by
  have ea := abs_le.mp (discrepancy A splitA)
  have eb := abs_le.mp (discrepancy B splitB)
  have norm : |(u - γ / 4 * d) * s| ≤ 3 * (η * d) := by
    rw [abs_mul]
    exact mul_le_mul sc.close small (abs_nonneg _) (by norm_num)
  have eq := congrArg (fun z : ℝ => γ / 4 * z) balance
  have raw : |(∑ x ∈ A, r x) - (∑ x ∈ B, r x) - s * u| ≤ (12 * (N + 2) + 3 * η) * d := by
    apply abs_le.mpr
    constructor <;> linarith only [ea.1, ea.2, eb.1, eb.2, sizeA, sizeB, eq,
      (abs_le.mp norm).1, (abs_le.mp norm).2]
  rw [← sum_div, ← sum_div, ← sub_div, ← mul_div_cancel_right₀ s sc.up.ne',
    ← sub_div, abs_div, abs_of_pos sc.up, div_le_div_iff₀ sc.up sc.gp]
  refine (mul_le_mul_of_nonneg_right raw sc.gp.le).trans ?_
  have slack : 12 * (N + 2) + 3 * η ≤ 61 / 5 * (N + 2) := by
    linarith only [sc.tiny, sc.nn]
  have e := mul_le_mul_of_nonneg_right slack (mul_pos sc.dp sc.gp).le
  have h := mul_le_mul_of_nonneg_left sc.lower (show 0 ≤ 61 * (N + 2) by linarith only [sc.nn])
  linarith only [e, h]

end BoundaryScale
end MultiTotal.Walk
