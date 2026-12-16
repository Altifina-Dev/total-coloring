import MultiTotalNext.RoundStageResidual
import TotalColoring.EvenHostPowers

/-!
# Cost of one full stage

The missed term r/n₀ is absorbed in the coefficient 46. The coefficient
15 includes all 23 d^(3/4) new incidences allowed during restoration.
-/

namespace MultiTotal.Stage

open TotalColoring.Split
noncomputable section

def root (d : ℕ) := (d : ℝ) ^ ((1 : ℝ) / 8)

def vol (d N : ℕ) := Real.sqrt N * (d : ℝ) ^ ((7 : ℝ) / 8)

def drop (d N : ℕ) (γ : ℝ) :=
  18 / (γ ^ 2 * (ticks d : ℝ) ^ 2) + 46 * Real.sqrt N / (γ * root d)

variable {d j N k t : ℕ} {γ g : ℝ}

theorem absorb (big : 37 ^ 8 ≤ d) (np : 0 < N) : 37 * err d ≤ vol d N := by
  have cmp := TotalColoring.EvenHost.separated (d := d) (by omega) big
  have one : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast np)
  exact cmp.trans (le_mul_of_one_le_left (by unfold TotalColoring.EvenHost.scale; positivity) one)

theorem target (w : Width d j) (gp : 0 < γ) (slack : 6 ≤ γ * ticks d)
    (large : γ * d / 2 ≤ t) : γ * d / 3 ≤ ((t - 2 ^ j : ℕ) : ℝ) := by
  have low := mul_le_mul_of_nonneg_left w.upper gp.le
  have limit := mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg (α := ℝ) (2 ^ j))
  have qt : 2 ^ j ≤ t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [low, limit, large, Nat.cast_nonneg (α := ℝ) (2 ^ j)]
  rw [Nat.cast_sub qt]
  linarith only [low, limit, large]

theorem loss_budget (w : Width d j) (gp : 0 < γ) (np : 0 < N) (big : 37 ^ 8 ≤ d)
    (low : γ * ticks d / 3 ≤ k)
    (high : γ * d / 3 ≤ ((t - 2 ^ j : ℕ) : ℝ)) :
    2 * ((2 ^ j : ℕ) : ℝ) / k + ((2 ^ j : ℕ) : ℝ) / ((N * d : ℕ) : ℝ) + 15 * vol d N ≤
      drop d N γ * ((t - 2 ^ j : ℕ) : ℝ) := by
  have tp : 0 < (ticks d : ℝ) := by linarith only [w.large]
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr w.dp
  have rp : 0 < root d := Real.rpow_pos_of_pos dp _
  have small : ((2 ^ j : ℕ) : ℝ) / ((N * d : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (Nat.mul_pos np w.dp))).mpr
      (Nat.cast_le.mpr (w.small.trans (Nat.le_mul_of_pos_left d np)))
  have a : 2 * ((2 ^ j : ℕ) : ℝ) / k ≤
      18 / (γ ^ 2 * (ticks d : ℝ) ^ 2) * (γ * d / 3) := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) low).trans
    field_simp
    linarith only [w.upper]
  have ident : vol d N * root d = Real.sqrt N * d := by
    unfold vol root
    rw [mul_assoc, ← Real.rpow_add dp]
    norm_num
  have b : ((2 ^ j : ℕ) : ℝ) / ((N * d : ℕ) : ℝ) + 15 * vol d N ≤
      46 * Real.sqrt N / (γ * root d) * (γ * d / 3) := by
    have unit : 1 ≤ err d := by simpa [err] using err_mono w.dp
    have eq : 46 * Real.sqrt N / (γ * root d) * (γ * d / 3) = 46 * vol d N / 3 := by
      field_simp
      linarith only [ident]
    rw [eq]
    linarith only [unit, small, absorb big np]
  unfold drop
  refine le_trans ?_ (mul_le_mul_of_nonneg_left high (by positivity))
  linarith only [a, b]

theorem corrected (w : Width d j) (gp : 0 < γ) (np : 0 < N) (big : 37 ^ 8 ≤ d)
    (kp : 0 < k) (low : γ * ticks d / 3 ≤ k) (fit : 2 ^ j * k ≤ t)
    (high : γ * d / 3 ≤ ((t - 2 ^ j : ℕ) : ℝ)) (nn : 0 ≤ g) (le : g ≤ 1) :
    (1 - rate (N*d) k) * (1 - g) * t + 2 * rate (N*d) k * ((2 ^ j : ℕ) : ℝ) +
      14 * vol d N + 23 * err d ≤ (1 - (g - drop d N γ)) * ((t - 2 ^ j : ℕ) : ℝ) := by
  have qt := (Nat.le_mul_of_pos_right (2^j) kp).trans fit
  have a : 0 < (k : ℝ) := Nat.cast_pos.mpr kp
  obtain ⟨pn, pu, _⟩ := rate_bounds (Nat.mul_pos np w.dp) kp
  have mass : ((2 ^ j : ℕ) : ℝ) - ((2 ^ j : ℕ) : ℝ) / ((N * d : ℕ) : ℝ) ≤
      rate (N*d) k * t := by
    have h : ((2 ^ j : ℕ) : ℝ) * (k : ℝ) ≤ t := by exact_mod_cast fit
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h pn)
    unfold rate
    field_simp
    linarith
  have main := mul_le_mul_of_nonneg_left mass (sub_nonneg.mpr le)
  have cut := mul_le_mul_of_nonneg_right pu (Nat.cast_nonneg (α := ℝ) (2^j))
  have budget := loss_budget w gp np big low high
  have good := mul_nonneg nn (show 0 ≤ ((2 ^ j : ℕ) : ℝ) / ((N * d : ℕ) : ℝ) by positivity)
  have en : 0 ≤ err d := by unfold err; positivity
  rw [Nat.cast_sub qt] at budget ⊢
  simp only [div_eq_mul_inv] at main cut budget good
  linarith only [main, cut, budget, good, en, absorb big np]

end
end MultiTotal.Stage
