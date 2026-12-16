import MultiBalance.PaperChoices
import TotalColoring.KempeLight

/-! The depth of the final division is fixed before the choice of z.
The minimum degree needed to fit that division may depend on the
reserve fraction. -/

namespace MultiTotal.Bits

open TotalColoring.Kempe
noncomputable section

def scaleLimit (k : ℕ) (ν : ℝ) : ℝ :=
  min (1 / Real.exp (max 1 ((k:ℝ) / ν)))
    (min 1 ((10:ℝ)^(-13:ℤ) * ν / (512 * 2^((k+1)^3))))

theorem scaleLimit_pos (k : ℕ) {ν : ℝ} (vp : 0 < ν) : 0 < scaleLimit k ν := by
  unfold scaleLimit
  positivity

theorem scale_bounds {k : ℕ} (kp : 0 < k) {ν z : ℝ} (vp : 0 < ν) (zp : 0 < z)
    (small : z ≤ scaleLimit k ν) :
    Graph.weightThreshold z ≤ (ν / (k:ℝ))^2 ∧
    z^2 ≤ (10:ℝ)^(-13:ℤ) * ν / (512 * 2^((k+1)^3)) := by
  obtain ⟨cut,rest⟩ := le_min_iff.mp small
  obtain ⟨one,tiny⟩ := le_min_iff.mp rest
  have sq : z^2 ≤ z := by
    rw [sq]
    exact mul_le_of_le_one_left zp.le one
  refine ⟨?_,sq.trans tiny⟩
  have log : max 1 ((k:ℝ)/ν) ≤ Real.log (1/z^2) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by positivity),le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp (sq.trans cut)
  obtain ⟨lo,hi⟩ := max_le_iff.mp log
  have kr : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  calc
    Graph.weightThreshold z ≤ 1 / (((k:ℝ)/ν)^2) :=
      one_div_le_one_div_of_le (by positivity)
        ((pow_le_pow_left₀ (by positivity) hi 2).trans
          (pow_le_pow_right₀ lo (by decide : (2:ℕ) ≤ 8)))
    _ = _ := by field_simp

theorem scale_sufficient {k d b : ℕ} (hk : 4*85^4 ≤ k) {ν z γ₁ : ℝ}
    (vp : 0 < ν) (vl : ν ≤ 1) (zp : 0 < z) (small : z ≤ scaleLimit k ν)
    (low : Graph.gain z/32 < γ₁) (large : (2:ℝ)^((k+1)^3) ≤ γ₁*d)
    (fit : γ₁*d ≤ ((2^b:ℕ):ℝ)) :
    ∃ n : ℕ, Scale (2^b) d k n (z^2) ν (Graph.weightThreshold z) := by
  have kp : 0 < k := lt_of_lt_of_le (by decide) hk
  obtain ⟨height,tiny⟩ := scale_bounds kp vp zp small
  have cover := large.trans fit
  rw [Nat.cast_pow,Nat.cast_ofNat] at cover
  have depth : (k+1)^3 ≤ b :=
    (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp cover
  refine ⟨b-(k+1)^3,?_,hk,vp,vl,by positivity,height,tiny,?_⟩
  · rw [Nat.sub_add_cancel depth]
  · have eq : (10:ℝ)^(-13:ℤ)*z^2 = Graph.gain z := by
      rw [Graph.gain,show (10:ℝ)^(-13:ℤ) = 1/10^13 by norm_num]
      ring
    rw [eq,← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right low.le (Nat.cast_nonneg d)).trans fit

theorem scale_cutoff (k : ℕ) (hk : 4*85^4 ≤ k) {ν : ℝ} (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℝ, 0 < z → z ≤ c₀ →
      ∀ γ₁ : ℝ, Graph.gain z/32 < γ₁ → ∃ D : ℕ, ∀ d ≥ D, ∀ b : ℕ,
        γ₁*d ≤ ((2^b:ℕ):ℝ) →
        ∃ n : ℕ, Scale (2^b) d k n (z^2) ν (Graph.weightThreshold z) := by
  refine ⟨scaleLimit k ν,scaleLimit_pos k vp,?_⟩
  intro z zp small γ₁ low
  have gp : 0 < γ₁ := lt_trans (by unfold Graph.gain; positivity) low
  obtain ⟨D,start⟩ := exists_nat_ge ((2:ℝ)^((k+1)^3)/γ₁)
  refine ⟨D,?_⟩
  intro d hd b fit
  apply scale_sufficient hk vp vl zp small low _ fit
  rw [mul_comm]
  exact (div_le_iff₀ gp).mp (start.trans (Nat.cast_le.mpr hd))

end
end MultiTotal.Bits
