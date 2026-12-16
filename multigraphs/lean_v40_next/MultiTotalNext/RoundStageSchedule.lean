import MultiTotalNext.RoundStageCost

/-!
# The cumulative gap budget

Use log d ≤ 56 d^(1/56) as in v66 RestoreGapScale. The strict
dyadic width bound controls the number of stages even with the
ceiling in t₂, and the constants are those of v40 Section 7.
-/

namespace MultiTotal.Stage

open Real
noncomputable section

def totalDrop (d N : ℕ) (γ : ℝ) :=
  40 / (γ ^ 2 * ticks d) + 150 * Real.sqrt N * ticks d / (γ * root d)

variable {d j N : ℕ} {β γ : ℝ}

theorem Width.cumulative (w : Width d j) (gp : 0 < γ) (np : 0 < N) :
    (2 * (ticks d : ℝ) + 1) * drop d N γ ≤ totalDrop d N γ := by
  have tp : 0 < (ticks d : ℝ) := by linarith only [w.large]
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr w.dp
  have rp : 0 < root d := Real.rpow_pos_of_pos dp _
  unfold drop totalDrop
  rw [mul_add]
  apply add_le_add
  · field_simp
    linarith only [w.large]
  · field_simp
    linarith only [w.large]

private theorem large_root (dp : 0 < (d : ℝ)) (one : 1 ≤ log d) (bp : 0 < β) (gp : 0 < γ)
    (large : 56 * (3600 * Real.sqrt N * 56 ^ 6 / (β * γ)) ≤ log d) :
    150 * Real.sqrt N * ticks d / (γ * root d) ≤ β / 12 := by
  let u := (d : ℝ) ^ ((1 : ℝ) / 56)
  have up : 0 < u := rpow_pos_of_pos dp _
  have bound : log d ≤ 56 * u := by
    have le := log_le_sub_one_of_pos up
    have eq : log u = 1 / 56 * log d := log_rpow dp _
    linarith only [le, eq]
  have high : 3600 * Real.sqrt N * 56 ^ 6 ≤ u * (β * γ) :=
    (div_le_iff₀ (by positivity)).mp (by linarith only [large, bound])
  have power : root d = u ^ 7 := by
    unfold u root
    rw [← Real.rpow_mul_natCast dp.le]
    norm_num
  have small : (ticks d : ℝ) ≤ 2 * (56 * u) ^ 6 := by
    have x : (ticks d : ℝ) < log d ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have y := one_le_pow₀ one (n := 6)
    have z := pow_le_pow_left₀ (zero_le_one.trans one) bound 6
    linarith only [x,y,z]
  rw [power, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left small (Real.sqrt_nonneg N),
    mul_le_mul_of_nonneg_right high (show 0 ≤ u ^ 6 by positivity)]

theorem asymptotic (N : ℕ) (β γ : ℝ) (bp : 0 < β) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, 37 ^ 8 ≤ d ∧ 6 ≤ γ * ticks d ∧
      3 + 8 / γ ≤ γ * d / 4 ∧ totalDrop d N γ ≤ β / 6 := by
  let a := 480 / (β * γ ^ 2)
  let b := 56 * (3600 * Real.sqrt N * 56 ^ 6 / (β * γ))
  let c := 4 * (3 + 8 / γ) / γ
  let cutoff := max 1 (max a (max b (max c (6 / γ))))
  refine ⟨max (37 ^ 8) ⌈exp cutoff⌉₊, ?_⟩
  intro d hd
  obtain ⟨big, high⟩ := max_le_iff.mp hd
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast high)
  have dp := (exp_pos _).trans_le ed
  have level : cutoff ≤ log d := by
    apply exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨one, more⟩ := max_le_iff.mp level
  obtain ⟨ha, more⟩ := max_le_iff.mp more
  obtain ⟨hb, more⟩ := max_le_iff.mp more
  obtain ⟨hc, hg⟩ := max_le_iff.mp more
  have enough : log d ≤ ticks d :=
    ((pow_one _).symm.trans_le (pow_le_pow_right₀ one (by decide : 1 ≤ 6))).trans (Nat.le_ceil _)
  have tp := zero_lt_one.trans_le (one.trans enough)
  have cost : 40 / (γ ^ 2 * ticks d) ≤ β / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold a at ha
    linarith only [(div_le_iff₀ (by positivity)).mp (ha.trans enough)]
  refine ⟨big, ?_, ?_, ?_⟩
  · linarith only [(div_le_iff₀ gp).mp (hg.trans enough)]
  · unfold c at hc
    have limit : 4 * (3 + 8 / γ) / γ ≤ (d : ℝ) :=
      hc.trans ((log_le_sub_one_of_pos dp).trans (sub_le_self _ zero_le_one))
    linarith only [(div_le_iff₀ gp).mp limit]
  · unfold totalDrop
    linarith only [cost, large_root (N := N) dp one bp gp hb]

end
end MultiTotal.Stage
