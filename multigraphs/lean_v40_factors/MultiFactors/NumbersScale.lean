import MultiFactors.Numbers
import Mathlib.Tactic.Ring

/-! Scale the representative counts at both the global density
and the density of a type. The latter uses two estimates for b,
one linear in the chosen coefficient and one quadratic. -/

namespace MultiTotal.Division

private theorem expenses (D : ℕ) (b θ h : ℝ) (dp : 0 < D) (tp : 0 < θ)
    (hp : 0 < h) (cap : b ≤ 2*h*D^2) (root : b ≤ 2*h^2*D^2) :
    b/D ≤ 2*(h*D) ∧ Real.sqrt (2*b) ≤ 2*(h*D) ∧ b/(θ*D) ≤ 2*(h*D/θ) := by
  have pay : b/D ≤ 2*(h*D) := by
    rw [div_le_iff₀ (by positivity : 0 < (D:ℝ))]
    exact cap.trans_eq (by ring)
  refine ⟨pay,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩,?_⟩
  · linarith only [root]
  · rw [mul_comm θ,← div_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right pay tp.le

private theorem scale_numbers (μ D : ℕ) (b θ h : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (tl : θ ≤ 1) (hp : 0 < h)
    (cap : b ≤ 2*h*D^2) (root : b ≤ 2*h^2*D^2) (large : 1 ≤ h*D) :
    numberBound μ D b θ ≤ 10^5*(μ:ℝ)*(h*D/θ) := by
  obtain ⟨a,u,v⟩ := expenses D b θ h dp tp hp cap root
  have room : h*D ≤ h*D/θ :=
    (le_div_iff₀ tp).mpr (mul_le_of_le_one_right (by positivity) tl)
  have terms : 2 + b/D + Real.sqrt (2*b) + b/(θ*D) ≤ 8*(h*D/θ) := by
    linarith only [a,u,v,large,room]
  have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
  have paid := mul_le_mul_of_nonneg_left terms (Nat.cast_nonneg (α := ℝ) μ)
  have cover := le_mul_of_one_le_left (show 0 ≤ h*D/θ by positivity) one
  unfold numberBound
  linarith only [paid,cover,large,room,a]

theorem numberBound_scale (μ D : ℕ) (b θ η : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (tl : θ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (cap : b ≤ 2*η*D^2) (large : 1 ≤ Real.sqrt η * D) :
    numberBound μ D b θ ≤ 10^5*(μ:ℝ)*Real.sqrt η/θ*D := by
  have le : η ≤ Real.sqrt η := Real.le_sqrt_of_sq_le (by nlinarith only [ep,el])
  have step : b ≤ 2*Real.sqrt η*D^2 :=
    cap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (by norm_num)) (sq_nonneg _))
  refine (scale_numbers μ D b θ (Real.sqrt η) mp dp tp tl (by positivity) step
    (by rwa [Real.sq_sqrt ep.le]) large).trans_eq ?_
  ring

theorem numberBound_type (μ D N : ℕ) (b θ α : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (tl : θ ≤ 1) (ap : 0 < α) (al : α ≤ 1)
    (cap : b ≤ 2*((N:ℝ)+2)*α*D^2) (large : 1 ≤ Real.sqrt α * D) :
    numberBound μ D b θ ≤ 10^5*(μ:ℝ)*(N+2)*Real.sqrt α/θ*D := by
  let L := (N:ℝ)+2
  have one : 1 ≤ L := by unfold L; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have lp : 0 < L := zero_lt_one.trans_le one
  have le : α ≤ Real.sqrt α := Real.le_sqrt_of_sq_le (by nlinarith only [ap,al])
  have bound : b ≤ 2*(L*α)*D^2 := by rw [← mul_assoc]; exact cap
  have first : L*α ≤ L*Real.sqrt α := mul_le_mul_of_nonneg_left le lp.le
  have second : L*α ≤ (L*Real.sqrt α)^2 := by
    rw [mul_pow,Real.sq_sqrt ap.le]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [one]) ap.le
  have step (x : ℝ) (h : L*α ≤ x) : b ≤ 2*x*D^2 := bound.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (sq_nonneg _))
  have room : 1 ≤ L*Real.sqrt α*D :=
    large.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) one) (Nat.cast_nonneg _))
  refine (scale_numbers μ D b θ (L*Real.sqrt α) mp dp tp tl (by positivity)
    (step _ first) (step _ second) room).trans_eq ?_
  unfold L
  ring

/-- For the larger printed upper estimate one uses the smallness of
either θ or η in addition to the size of D. -/
theorem numberLimit_le (μ D : ℕ) (b θ η : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (tl : θ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (tiny : θ ≤ 1/2 ∨ η ≤ 1/4) (cap : b ≤ 2*η*D^2) (large : 4 ≤ Real.sqrt η * D) :
    numberLimit μ D b θ ≤ 10^5*(μ:ℝ)*Real.sqrt η/θ*D := by
  let h := Real.sqrt η
  have hp : 0 < h := Real.sqrt_pos.mpr ep
  have le : η ≤ h := Real.le_sqrt_of_sq_le (by nlinarith only [ep,el])
  have first : b ≤ 2*h*D^2 := cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left le (by norm_num)) (sq_nonneg _))
  obtain ⟨a,u,v⟩ := expenses D b θ h dp tp hp first (by unfold h; rwa [Real.sq_sqrt ep.le])
  have room : h*D ≤ h*D/θ :=
    (le_div_iff₀ tp).mpr (mul_le_of_le_one_right (by positivity) tl)
  change 4 ≤ h * D at large
  have terms : 2 + b/D + Real.sqrt (2*b) + b/(θ*D) ≤ 4.5*(h*D/θ) := by
    rcases tiny with th | et
    · have twice : 2*(h*D) ≤ h*D/θ := by
        rw [le_div_iff₀ tp]
        linarith only [mul_le_mul_of_nonneg_left th (show 0 ≤ h*D by positivity)]
      linarith only [a,u,v,large,room,twice]
    · have half : 2*η ≤ h := Real.le_sqrt_of_sq_le (by nlinarith only [ep,et])
      have small : b/D ≤ h*D := by
        rw [div_le_iff₀ (by positivity : 0 < (D:ℝ))]
        exact cap.trans ((mul_le_mul_of_nonneg_right half (sq_nonneg _)).trans_eq (by ring))
      have scaled : b/(θ*D) ≤ h*D/θ := by
        rw [mul_comm θ,← div_div]
        exact div_le_div_of_nonneg_right small tp.le
      linarith only [small,u,scaled,large,room]
  have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
  have paid := mul_le_mul_of_nonneg_left terms (Nat.cast_nonneg (α := ℝ) μ)
  have cover := le_mul_of_one_le_left (show 0 ≤ h*D/θ by positivity) one
  refine le_trans (b := 10^5*(μ:ℝ)*(h*D/θ)) ?_ (by unfold h; exact le_of_eq (by ring))
  unfold numberLimit
  linarith only [paid,cover,large,room,a]

end MultiTotal.Division
