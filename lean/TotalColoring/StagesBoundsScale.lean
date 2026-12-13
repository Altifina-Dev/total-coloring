import TotalColoring.StagesData

/-! A common error budget for all test sizes in a sequence of stages.
The slack of two units pays for the main term on a singleton. -/

namespace TotalColoring.Stages

open Split Real

variable {d N r n : ℕ} {L γ : ℝ}

structure Bounds (d N r n : ℕ) (γ L : ℝ) : Prop where
  dp : (0 : ℝ) < d
  dn : d ≤ N
  rd : r ≤ d
  hi : (N : ℝ) ≤ L * d
  lo : 1 ≤ L
  gp : 0 < γ
  gl : γ ≤ 1
  room : 2 / L + 6 / (L * γ) ≤ 1
  ratio : (r : ℝ) / N ≤ 2 / L
  grant_le : ∀ s : ℕ, s ≤ 1001 * N →
    s * grant d N r n γ + n * (18 * err d) + 2 ≤ s * (6 / (L * γ)) + Restore.allowance d
  sample : Restore.allowance d + 2003 * L * Round.eighth d ≤ d / L

private theorem error_cost (C : ℝ) (cp : 0 ≤ C) (dp : (0 : ℝ) < d)
    (log1 : 1 ≤ log d) (big : (3 * C + 2) * 140 ^ 7 ≤ log d)
    (steps : (n : ℝ) ≤ 3 * log d ^ 6) :
    C * (n * err d) + 2 ≤ Restore.allowance d := by
  have one : (1 : ℝ) ≤ d := by linarith only [log_le_sub_one_of_pos dp, log1]
  have low : log d / 140 ≤ exp (log d / 140) := by
    linarith only [Real.add_one_le_exp (log d / 140)]
  have ln := zero_le_one.trans log1
  have budget : C * n + 2 ≤ (d : ℝ) ^ ((1 : ℝ) / 20) := by
    calc
      _ ≤ (3 * C + 2) * log d ^ 6 := by
        linarith only [mul_le_mul_of_nonneg_left steps cp, one_le_pow₀ log1 (n := 6)]
      _ ≤ (log d / 140) ^ 7 := by
        linarith only [mul_le_mul_of_nonneg_right big (pow_nonneg ln 6)]
      _ ≤ exp (log d / 140) ^ 7 := pow_le_pow_left₀ (by positivity) low 7
      _ = _ := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos dp]
        congr 1
        push_cast
        ring
  have en : 1 ≤ err d := Real.one_le_rpow one (by norm_num)
  calc
    _ ≤ (C * n + 2) * err d := by linarith only [en]
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 20) * err d :=
      mul_le_mul_of_nonneg_right budget (zero_le_one.trans en)
    _ = _ := by
      unfold err Restore.allowance
      rw [← Real.rpow_add dp, show (1 : ℝ) / 20 + 3 / 4 = 4 / 5 by norm_num]

private theorem sample_cost (lp : 0 < L) (dp : (0 : ℝ) < d)
    (log1 : 1 ≤ log d) (big : 8 * L * (1 + 2003 * L) ≤ log d) :
    Restore.allowance d + 2003 * L * Round.eighth d ≤ d / L := by
  have one : (1 : ℝ) ≤ d := by linarith only [log_le_sub_one_of_pos dp, log1]
  have mono : Restore.allowance d ≤ Round.eighth d :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have lim : L * (1 + 2003 * L) ≤ (d : ℝ) ^ ((1 : ℝ) / 8) := by
    have low := Real.add_one_le_exp (log d * (1 / 8))
    rw [Real.rpow_def_of_pos dp]
    linarith only [low, big]
  rw [le_div_iff₀ lp]
  calc
    _ ≤ L * (1 + 2003 * L) * Round.eighth d := by
      linarith only [mul_le_mul_of_nonneg_left mono lp.le]
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 8) * Round.eighth d :=
      mul_le_mul_of_nonneg_right lim (Real.rpow_nonneg dp.le _)
    _ = _ := by
      unfold Round.eighth
      rw [← Real.rpow_add dp, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]

private theorem grant_cost (lp : 0 < L) (gp : 0 < γ) (dp : (0 : ℝ) < d)
    (np : (0 : ℝ) < N) (hi : (N : ℝ) ≤ L * d) (ratio : (r : ℝ) / N ≤ 2 / L)
    (paid : (18 + 1001 * L * 51 / γ) * (n * err d) + 2 ≤ Restore.allowance d)
    (s : ℕ) (size : s ≤ 1001 * N) :
    s * grant d N r n γ + n * (18 * err d) + 2 ≤
      s * (6 / (L * γ)) + Restore.allowance d := by
  have unit : grant d N r n γ ≤ 6 / (L * γ) + 51 * (n * err d) / (γ * d) := by
    calc
      _ = (3 / γ) * ((r : ℝ) / N) + 51 * (n * err d) / (γ * d) := by
        unfold grant
        field_simp
        ring
      _ ≤ (3 / γ) * (2 / L) + 51 * (n * err d) / (γ * d) :=
        add_le_add_left (mul_le_mul_of_nonneg_left ratio (by positivity)) _
      _ = _ := by field_simp; ring
  have le : (s : ℝ) ≤ 1001 * (L * d) := by
    have h : (s : ℝ) ≤ 1001 * N := by exact_mod_cast size
    exact h.trans (mul_le_mul_of_nonneg_left hi (by norm_num))
  have extra : s * (51 * (n * err d) / (γ * d)) ≤ (1001 * L * 51 / γ) * (n * err d) := by
    refine (mul_le_mul_of_nonneg_right le (by unfold err; positivity :
      0 ≤ 51 * (n * err d) / (γ * d))).trans_eq ?_
    field_simp
  linarith only [paid, extra, mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg s)]

theorem bounds (L γ : ℝ) (lo : 1 ≤ L) (gp : 0 < γ) (gl : γ ≤ 1)
    (room : 2 / L + 6 / (L * γ) ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ N r n : ℕ, (n : ℝ) ≤ 3 * (Real.log d) ^ 6 →
      r ≤ d → d ≤ N → L * d / 2 ≤ N → (N : ℝ) ≤ L * d → Bounds d N r n γ L := by
  let C := 18 + 1001 * L * 51 / γ
  let cutoff := max 1 (max ((3 * C + 2) * 140 ^ 7) (8 * L * (1 + 2003 * L)))
  refine ⟨⌈exp cutoff⌉₊, ?_⟩
  intro d hd N r n steps rd dn high hi
  have lp := zero_lt_one.trans_le lo
  have large : exp cutoff ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have dp := (exp_pos _).trans_le large
  have np := dp.trans_le (Nat.cast_le.mpr dn)
  have logd : cutoff ≤ Real.log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨log1, big⟩ := max_le_iff.mp logd
  obtain ⟨first, second⟩ := max_le_iff.mp big
  have ratio : (r : ℝ) / N ≤ 2 / L := by
    rw [div_le_div_iff₀ np lp]
    linarith only [high, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rd) lp.le]
  have paid := error_cost C (by unfold C; positivity) dp log1 first steps
  exact ⟨dp, dn, rd, hi, lo, gp, gl, room, ratio,
    grant_cost lp gp dp np hi ratio paid, sample_cost lp dp log1 second⟩

end TotalColoring.Stages
