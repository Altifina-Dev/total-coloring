import TotalColoring.SelectionLocalMaskCounts

/-!
# A uniform polynomial for the screening dependency degree

All six variable counts may grow as a common constant times a power of
the degree. The coefficient below is the original dependency formula
evaluated at degree one with all six counts equal to the constant.
The exponent uses only the route length, the number of rounds and the
common exponent. In particular neither depends on the order of the host.
-/

namespace TotalColoring.Oriented.System.Zones

open Selection
noncomputable section

/-- The three bounds supplied by `screened_counts` after the conflict
neighbourhoods have been expanded through R rounds. -/
def screenedLimit (n R d B L colours a u u' : ℕ) :=
  let M := maskCap n colours B L
  let V := colours * routeCap n B
  dependencyLimit (2 * ((d + 1) * V)) (max (d * (V * M)) u) (M * (2 * a) + u') R

def growthCoefficient (n R C₀ : ℕ) := screenedLimit n R 1 C₀ C₀ C₀ C₀ C₀ C₀

def growthExponent (n R h : ℕ) :=
  let t := h + h * (2 * n + 3)
  let radius := (1 + t) * (2 * R)
  (1 + (t + t) + radius) + (radius + (t + h))

section Bounds

variable {x y d a b i j : ℕ}

private theorem raise_power (hd : 1 ≤ d) (hx : x ≤ a * d ^ i) (hij : i ≤ j) :
    x ≤ a * d ^ j := hx.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ hd hij))

private theorem unit_power (hd : 1 ≤ d) (j : ℕ) : 1 ≤ 1 * d ^ j :=
  raise_power hd (i := 0) (by simp) (Nat.zero_le _)

private theorem add_power (hx : x ≤ a * d ^ i) (hy : y ≤ b * d ^ i) :
    x + y ≤ (a + b) * d ^ i := by
  rw [add_mul]
  exact Nat.add_le_add hx hy

private theorem scale_power (k : ℕ) (hx : x ≤ a * d ^ i) : k * x ≤ k * a * d ^ i := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hx

private theorem mul_power (hx : x ≤ a * d ^ i) (hy : y ≤ b * d ^ j) :
    x * y ≤ a * b * d ^ (i + j) := by
  rw [pow_add, mul_mul_mul_comm a b]
  exact Nat.mul_le_mul hx hy

private theorem pow_power (hx : x ≤ a * d ^ i) (k : ℕ) :
    x ^ k ≤ a ^ k * d ^ (i * k) := by
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.zero_le _) hx k

private theorem max_power (hx : x ≤ a * d ^ i) (hy : y ≤ b * d ^ i) :
    max x y ≤ max a b * d ^ i :=
  max_le (hx.trans (Nat.mul_le_mul_right _ (le_max_left a b)))
    (hy.trans (Nat.mul_le_mul_right _ (le_max_right a b)))

end Bounds

variable {d B L colours a u u' C₀ h : ℕ}

theorem routeCap_growth (n : ℕ) (hd : 1 ≤ d) (support : B ≤ C₀ * d ^ h) :
    routeCap n B ≤ routeCap n C₀ * d ^ (h * (2 * n + 3)) :=
  scale_power _ (pow_power (add_power (scale_power 2 support) (unit_power hd h)) _)

theorem maskCap_growth (n : ℕ) (hd : 1 ≤ d) (support : B ≤ C₀ * d ^ h)
    (cores : L ≤ C₀ * d ^ h) (palette : colours ≤ C₀ * d ^ h) :
    maskCap n colours B L ≤ maskCap n C₀ C₀ C₀ * d ^ (h + h * (2 * n + 3)) := by
  have route := routeCap_growth n hd support
  exact add_power (add_power (scale_power _ (mul_power palette route))
    (mul_power cores route)) (unit_power hd _)

theorem screenedLimit_growth (n R : ℕ) (hd : 1 ≤ d)
    (support : B ≤ C₀ * d ^ h) (cores : L ≤ C₀ * d ^ h) (palette : colours ≤ C₀ * d ^ h)
    (vertices : a ≤ C₀ * d ^ h) (loads : u ≤ C₀ * d ^ h) (reverseLoads : u' ≤ C₀ * d ^ h) :
    screenedLimit n R d B L colours a u u' ≤ growthCoefficient n R C₀ * d ^ growthExponent n R h := by
  let t := h + h * (2 * n + 3)
  have degree : d ≤ 1 * d ^ 1 := by simp
  have visit := mul_power palette (routeCap_growth n hd support)
  have mask := maskCap_growth n hd support cores palette
  have conflict := scale_power 2 (mul_power (add_power degree (unit_power hd 1)) visit)
  have radius := pow_power (add_power conflict (unit_power hd (1 + t))) (2 * R)
  have width := max_power (mul_power degree (mul_power visit mask))
    (raise_power hd loads (j := 1 + (t + t)) (by unfold t; omega))
  have readers := add_power (mul_power mask (scale_power 2 vertices))
    (raise_power hd reverseLoads (j := t + h) (by omega))
  exact mul_power (mul_power width radius) (mul_power radius readers)

/-- Absorb the extra one in the denominator of the local lemma. -/
theorem screenedLimit_growth_real (n R : ℕ) (hd : 1 ≤ d)
    (support : B ≤ C₀ * d ^ h) (cores : L ≤ C₀ * d ^ h) (palette : colours ≤ C₀ * d ^ h)
    (vertices : a ≤ C₀ * d ^ h) (loads : u ≤ C₀ * d ^ h) (reverseLoads : u' ≤ C₀ * d ^ h) :
    (screenedLimit n R d B L colours a u u' : ℝ) + 1 ≤
      ((growthCoefficient n R C₀ : ℝ) + 1) * (d : ℝ) ^ growthExponent n R h := by
  have bound := screenedLimit_growth n R hd support cores palette vertices loads reverseLoads
  exact_mod_cast add_power bound (unit_power hd (growthExponent n R h))

theorem screened_risk (n R : ℕ) (hd : 1 ≤ d)
    (support : B ≤ C₀ * d ^ h) (cores : L ≤ C₀ * d ^ h) (palette : colours ≤ C₀ * d ^ h)
    (vertices : a ≤ C₀ * d ^ h) (loads : u ≤ C₀ * d ^ h) (reverseLoads : u' ≤ C₀ * d ^ h) :
    1 / (4 * (((growthCoefficient n R C₀ : ℝ) + 1) * (d : ℝ) ^ growthExponent n R h)) ≤
      localRisk (screenedLimit n R d B L colours a u u') := by
  unfold localRisk
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (screenedLimit_growth_real n R hd support cores palette vertices loads reverseLoads)
    (by norm_num))

end
end TotalColoring.Oriented.System.Zones
