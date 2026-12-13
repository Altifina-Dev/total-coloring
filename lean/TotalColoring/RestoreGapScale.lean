import TotalColoring.RoundScale
import TotalColoring.RoundGeometric

/-! The two reciprocal terms are small because every part has
degree at least the fifth power of the logarithm. For the other
terms use log d ≤ 56 d^(1/56). The sixth power of this estimate
still leaves one factor d^(1/56) to absorb any fixed coefficient. -/

namespace TotalColoring.Restore

open Real

private theorem lower_order {d : ℕ} {μ C : ℝ} (mp : 0 < μ) (cp : 0 < C)
    (dp : (0 : ℝ) < d) (one : 1 ≤ log d) (large : 56 * (C * 56 ^ 6 / μ) ≤ log d) :
    C * Round.eighth d * (log d) ^ 6 ≤ μ * d := by
  let u := (d : ℝ) ^ ((1 : ℝ) / 56)
  have up : 0 < u := rpow_pos_of_pos dp _
  have bound : log d ≤ 56 * u := by
    have le := log_le_sub_one_of_pos up
    have eq : log u = 1 / 56 * log d := log_rpow dp _
    linarith only [le, eq]
  have budget : C * 56 ^ 6 ≤ u * μ :=
    (div_le_iff₀ mp).mp (by linarith only [large, bound])
  have power : u ^ 7 * Round.eighth d = (d : ℝ) := by
    unfold u Round.eighth
    rw [← Real.rpow_mul_natCast dp.le, ← Real.rpow_add dp]
    norm_num
  have ep : 0 < Round.eighth d := Real.rpow_pos_of_pos dp _
  calc
    _ ≤ C * Round.eighth d * (56 * u) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans one) bound 6)
        (mul_nonneg cp.le ep.le)
    _ = (C * 56 ^ 6) * (u ^ 6 * Round.eighth d) := by ring
    _ ≤ (u * μ) * (u ^ 6 * Round.eighth d) :=
      mul_le_mul_of_nonneg_right budget (by positivity)
    _ = μ * (u ^ 7 * Round.eighth d) := by ring
    _ = _ := by rw [power]

private theorem ratio {μ r x : ℝ} (mp : 0 < μ) (rn : 0 ≤ r) (xp : 0 < x)
    (large : 1 / μ ≤ x) : r / x ≤ μ * r := by
  apply (div_le_iff₀ xp).mpr
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ mp).mp large) rn]

theorem gap_scale (β γ L : ℝ) (bp : 0 < β) (gp : 0 < γ) (lp : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ N k t r : ℕ, d ≤ N → (r : ℝ) * (Real.log d) ^ 6 ≤ d →
      γ * d / 2 ≤ ((t - r : ℕ) : ℝ) → t < r * (k + 2) → 0 < k →
      2 * (r : ℝ) / k + r / (N : ℝ) + 14 * Real.sqrt L * Round.eighth d + 5 * Split.err d ≤
        (β / (12 * (Real.log d) ^ 6)) * ((t - r : ℕ) : ℝ) := by
  let μ := β * γ / 96
  let C := 14 * Real.sqrt L + 5
  let cutoff := max 1 (max (1 / μ) (56 * (C * 56 ^ 6 / μ)))
  have mp : 0 < μ := by unfold μ; positivity
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨D, ready⟩ := Round.scale β γ bp gp
  refine ⟨max D ⌈exp cutoff⌉₊, ?_⟩
  intro d hd N k t r dn small high split kp
  obtain ⟨base, big⟩ := max_le_iff.mp hd
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast big)
  have dp := (exp_pos _).trans_le ed
  have level : cutoff ≤ log d := by
    apply exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨one, more⟩ := max_le_iff.mp level
  obtain ⟨large, cost⟩ := max_le_iff.mp more
  have start : 1 ≤ (d : ℝ) := by linarith only [one, log_le_sub_one_of_pos dp]
  have cap := (ready d base r (t - r) k small high ((Nat.sub_le t r).trans split.le)).1
  have enough : log d ≤ (k : ℝ) :=
    ((pow_one _).symm.trans_le (pow_le_pow_right₀ one (by decide : 1 ≤ 5))).trans cap
  have room : log d ≤ (N : ℝ) := by
    have le : (d : ℝ) ≤ N := by exact_mod_cast dn
    linarith only [le, log_le_sub_one_of_pos dp]
  have a := ratio mp (Nat.cast_nonneg (α := ℝ) r) (by exact_mod_cast kp : (0 : ℝ) < k)
    (large.trans enough)
  have b := ratio mp (Nat.cast_nonneg (α := ℝ) r) (zero_lt_one.trans_le (one.trans room))
    (large.trans room)
  have low : (2 * (r : ℝ) / k + r / (N : ℝ)) * (log d) ^ 6 ≤ 3 * μ * d := by
    have pair : 2 * (r : ℝ) / k + r / (N : ℝ) ≤ 3 * μ * r := by
      rw [mul_div_assoc]
      linarith only [a, b]
    exact (mul_le_mul_of_nonneg_right pair (by positivity : 0 ≤ (log d) ^ 6)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left small (by positivity))
  have rest : (14 * Real.sqrt L * Round.eighth d + 5 * Split.err d) * (log d) ^ 6 ≤ μ * d := by
    have cmp : Split.err d ≤ Round.eighth d :=
      Real.rpow_le_rpow_of_exponent_le start (by norm_num)
    refine le_trans ?_ (lower_order mp cp dp one cost)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    linarith only [cmp]
  have logpos : 0 < log d := zero_lt_one.trans_le one
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  unfold μ at low rest
  linarith only [low, rest, mul_le_mul_of_nonneg_left high bp.le]

end TotalColoring.Restore
