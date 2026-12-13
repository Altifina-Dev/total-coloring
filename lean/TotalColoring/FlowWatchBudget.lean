import TotalColoring.FlowWatchGrowth
import TotalColoring.FlowLoadsScale

/-! Section 7, predetermined visit and conflict thresholds. The
number of colors and the size of the host play no role in the
choice of degree threshold. -/

namespace TotalColoring.Host.Parts

open Restore
noncomputable section

def visitRate (γ z : ℝ) (n d : ℕ) := visitFactor γ z n * allowance d / d

def insertRate (γ z : ℝ) (n d : ℕ) := insertFactor γ z n * allowance d / d

structure VisitBudget (L γ z : ℝ) (n d k : ℕ) : Prop where
  large : 1 ≤ L
  gp : 0 < γ
  zp : 0 < z
  one : (1:ℝ) ≤ d
  pos : 0 < k
  size : (2*n+1 : ℝ) * k ≤ (d:ℝ)^((7:ℝ)/8)
  sets : 12 * (4*85^4 * (d:ℝ)^((1:ℝ)/3) + 4002 * L * d * visitRate γ z n d) ≤ k
  points : 12 * (allowance d + d * visitRate γ z n d) ≤ k
  incidence : ((2*n+1 : ℝ) * (↑(d+2 : ℕ) + 1)) * (1/2 : ℝ)^k ≤ 1/128
  conflict : 2 * n * visitRate γ z n d + n * insertRate γ z n d ≤ 1/100

variable {L γ z : ℝ}

theorem visit_budget (lp : 1 ≤ L) (gp : 0 < γ) (zp : 0 < z) (n : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ k : ℕ, VisitBudget L γ z n d k := by
  let v := visitFactor γ z n
  let q := insertFactor γ z n
  let A := max (512 * (2*n+1 : ℝ))
    (max (12 * (4*85^4 + 4002 * L * v)) (12 * (1 + v)))
  let B := max ((2*n+1 : ℝ) * (A+1)) (100 * (2*n*v+n*q))
  obtain ⟨D, large⟩ := visit_growth B
  refine ⟨D, ?_⟩
  intro d hd
  obtain ⟨one, paid⟩ := large d hd
  obtain ⟨major, minor⟩ := allowance_minor one
  have dp := zero_lt_one.trans_le one
  have ap : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have dn := zero_le_one.trans major
  have cp := mul_pos ap (zero_lt_one.trans_le major)
  let k := ⌈A * allowance d⌉₊
  have low : A * allowance d ≤ k := Nat.le_ceil _
  have low' := fun {x : ℝ} (h : x ≤ A) => (mul_le_mul_of_nonneg_right h dn).trans low
  have high : (k : ℝ) ≤ (A+1) * allowance d := by
    refine le_trans (Nat.ceil_lt_add_one cp.le).le ?_
    rw [add_mul, one_mul]
    exact add_le_add le_rfl major
  have enough := fun {x : ℝ} (h : x ≤ B) => (mul_le_mul_of_nonneg_right h dn).trans paid
  have visit : d * visitRate γ z n d = v * allowance d := by
    unfold visitRate v
    field_simp
  refine ⟨k, lp, gp, zp, one, Nat.cast_pos.mp (cp.trans_le low), ?_, ?_, ?_,
    visit_incidence_scale one (low' (le_max_left _ _)), ?_⟩
  · exact (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ (2*n+1 : ℝ))).trans
      ((mul_assoc _ _ _).symm.trans_le (enough (le_max_left _ _)))
  · rw [mul_assoc (4002*L) (d:ℝ), visit]
    refine le_trans ?_ (low' (le_trans (le_max_left _ _) (le_max_right _ _)))
    rw [mul_assoc 12, add_mul, mul_assoc (4002*L)]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left minor
      (by positivity)) le_rfl) (by norm_num)
  · rw [visit]
    refine le_trans ?_ (low' (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [mul_assoc 12, add_mul, one_mul]
  · have fit : 100 * (2*n*v+n*q) * allowance d ≤ d :=
      (enough (le_max_right _ _)).trans
        ((Real.rpow_le_rpow_of_exponent_le one (show (7:ℝ)/8 ≤ 1 by norm_num)).trans_eq
          (Real.rpow_one _))
    change 2 * n * (v * allowance d / d) + n * (q * allowance d / d) ≤ 1/100
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff₀ dp (by norm_num)]
    linarith only [fit]

end
end TotalColoring.Host.Parts
