import MultiTotalNext.RoundStagePlan

/-!
# Availability of original edges during restoration

The bound includes the initial joining edge in the odd case as well
as protection and all restoration steps. As in the gap estimate, use
a small positive power to absorb the logarithm.
-/

namespace MultiTotal.Stage

open Real TotalColoring.Split
noncomputable section

def allowance (d : ℕ) := (d : ℝ) ^ ((4 : ℝ) / 5)

def changes (d l : ℕ) (θ γ : ℝ) :=
  1 + 200 * log d ^ 2 / (θ * γ) + l * (23 * err d)

variable {d j l : ℕ} {θ γ : ℝ}

structure Room (d : ℕ) (θ γ : ℝ) : Prop where
  changes : Stage.changes d (2 * ticks d + 1) θ γ ≤ allowance d
  spare : allowance d ≤ γ * d / 12
  ticks : 12 ≤ γ * Stage.ticks d

private theorem powers (dp : 0 < (d : ℝ)) (one : 1 ≤ log d) (tp : 0 < θ) (gp : 0 < γ)
    (large : 140 * ((200 / (θ * γ) + 116) * 140 ^ 6) ≤ log d) :
    changes d (2 * ticks d + 1) θ γ ≤ allowance d := by
  let u := (d : ℝ) ^ ((1 : ℝ) / 140)
  have up : 0 < u := rpow_pos_of_pos dp _
  have bound : log d ≤ 140 * u := by
    have le := log_le_sub_one_of_pos up
    have eq : log u = 1 / 140 * log d := log_rpow dp _
    linarith only [le, eq]
  have budget : (200 / (θ * γ) + 116) * 140 ^ 6 ≤ u := by linarith only [bound, large]
  have power : u ^ 7 * err d = allowance d := by
    unfold u allowance err
    rw [← Real.rpow_mul_natCast dp.le, ← Real.rpow_add dp]
    norm_num
  have ep : 1 ≤ err d := by
    have pos : 0 < d := Nat.cast_pos.mp dp
    simpa [err] using err_mono pos
  have x := one_le_pow₀ one (n := 6)
  have y := pow_le_pow_right₀ one (by decide : 2 ≤ 6)
  have z : (ticks d : ℝ) < log d ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have t : 0 ≤ err d := zero_le_one.trans ep
  have c : 0 ≤ 200 / (θ * γ) := by positivity
  calc
    _ ≤ (200 / (θ * γ) + 116) * log d ^ 6 * err d := by
      unfold changes
      push_cast
      have m := mul_le_mul y ep zero_le_one (by positivity)
      have a := mul_le_mul_of_nonneg_left m c
      have b := mul_le_mul_of_nonneg_right
        (show 2 * (ticks d : ℝ) + 1 ≤ 5 * log d ^ 6 by linarith only [x,z]) t
      rw [mul_div_right_comm]
      linarith only [a, b, mul_le_mul x ep zero_le_one (by positivity)]
    _ ≤ (200 / (θ * γ) + 116) * (140 * u) ^ 6 * err d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans one) bound 6) (by positivity)) t
    _ = ((200 / (θ * γ) + 116) * 140 ^ 6) * u ^ 6 * err d := by ring
    _ ≤ u * u ^ 6 * err d := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right budget (by positivity)) t
    _ = allowance d := by rw [← power, pow_succ' u 6]

theorem room (θ γ : ℝ) (tp : 0 < θ) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, Room d θ γ := by
  let cutoff := max 1 (max (60 / γ) (140 * ((200 / (θ * γ) + 116) * 140 ^ 6)))
  refine ⟨⌈exp cutoff⌉₊, ?_⟩
  intro d hd
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have dp := (exp_pos _).trans_le ed
  have level : cutoff ≤ log d := by
    apply exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨one, more⟩ := max_le_iff.mp level
  obtain ⟨large, cost⟩ := max_le_iff.mp more
  refine ⟨powers dp one tp gp cost, ?_, ?_⟩
  · let v := (d : ℝ) ^ ((1 : ℝ) / 5)
    have vp : 0 < v := rpow_pos_of_pos dp _
    have bound : log d ≤ 5 * v := by
      have le := log_le_sub_one_of_pos vp
      have eq : log v = 1 / 5 * log d := log_rpow dp _
      linarith only [le, eq]
    have low : 12 ≤ γ * v := by
      linarith only [(div_le_iff₀ gp).mp (large.trans bound)]
    have power : v * allowance d = (d : ℝ) := by
      unfold v allowance
      rw [← Real.rpow_add dp]
      norm_num
    have budget := mul_le_mul_of_nonneg_right low (show 0 ≤ allowance d by unfold allowance; positivity)
    rw [mul_assoc, power] at budget
    linarith only [budget]
  · have enough : log d ≤ ticks d :=
      ((pow_one _).symm.trans_le (pow_le_pow_right₀ one (by decide : 1 ≤ 6))).trans (Nat.le_ceil _)
    linarith only [(div_le_iff₀ gp).mp (large.trans enough)]

theorem Room.bound (h : Room d θ γ) (w : Width d j) (limit : l * 2 ^ j ≤ d) :
    Stage.changes d l θ γ ≤ allowance d := by
  refine le_trans ?_ h.changes
  unfold Stage.changes
  have en : 0 ≤ err d := by unfold err; positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.le_succ l).trans (w.stages l limit))) (by positivity))

theorem Room.supply {t : ℕ} (h : Room d θ γ) (w : Width d j) (gp : 0 < γ)
    (high : γ * d / 2 ≤ t) :
    allowance d + γ * d / 3 ≤ ((t - 2 ^ j : ℕ) : ℝ) := by
  have width := mul_le_mul_of_nonneg_left w.upper gp.le
  have lo := mul_le_mul_of_nonneg_left h.ticks (Nat.cast_nonneg (α := ℝ) (2^j))
  have qt : 2 ^ j ≤ t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [width, lo, high, Nat.cast_nonneg (α := ℝ) (2 ^ j)]
  rw [Nat.cast_sub qt]
  linarith only [h.spare, width, lo, high]

end
end MultiTotal.Stage
