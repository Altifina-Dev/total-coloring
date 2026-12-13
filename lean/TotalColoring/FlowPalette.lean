import TotalColoring.FlowPaletteDyadic
import TotalColoring.FlowPaletteSmall
import TotalColoring.FlowTolerances
import TotalColoring.KempeLight

/-! Uniform choice of the two palettes. The dyadic reserve is fixed
before the degree threshold. Rounding the late palette only after the
degree is given preserves the density required by the early rounds. -/

namespace TotalColoring.Flow

noncomputable section

private theorem palette_for {ν : ℝ} (np : 0 < ν) (nl : ν ≤ 1)
    (k : ℕ) (hk : 4*85^4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ c →
      ∃ (γ : ℝ) (j : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 2 ≤ j ∧ Reserve.share j = γ/4 ∧
        ∃ D : ℕ, ∀ d ≥ D, ∃ p r k n : ℕ, r + p = d + 2 ∧
          (1 - gain w/2)*d ≤ (r:ℝ) ∧ d ≤ 2*r ∧ r ≤ d ∧
          γ*d ≤ p ∧ (p:ℝ) ≤ d/100 ∧ Kempe.Scale p d k n (w^2) ν (tailTheta w) := by
  have kp : 0 < k := lt_of_lt_of_le (by decide) hk
  obtain ⟨c,cp,control⟩ := palette_small np kp
  refine ⟨c,cp,?_⟩
  intro w wp small
  obtain ⟨one,height,tiny⟩ := control w wp small
  have pos : 0 < gain w := by unfold gain; positivity
  have cap : gain w ≤ 1/100 := by unfold gain; linarith only [one]
  obtain ⟨γ,j,low,high,hj,share⟩ := palette_reserve pos (by linarith only [cap])
  have gp : 0 < γ := lt_trans (by positivity) low
  obtain ⟨D,choose⟩ := palette_power gp ((k+1)^3) (show 0 < (k+1)^3 by positivity)
  refine ⟨γ,j,gp,by linarith only [high,cap],hj,share,D,?_⟩
  intro d hd
  obtain ⟨p,n,size,pp,lower,upper⟩ := choose d hd
  have dn := Nat.cast_nonneg (α := ℝ) d
  have bound : (p:ℝ) ≤ gain w * d / 4 := by
    linarith only [upper,mul_le_mul_of_nonneg_right high dn]
  have limit : (p:ℝ) ≤ d/100 := by
    linarith only [bound,dn,mul_le_mul_of_nonneg_right cap dn]
  have count : 100*p ≤ d := by
    exact_mod_cast (show 100*(p:ℝ) ≤ d from by linarith only [limit])
  let r := d + 2 - p
  have total : r + p = d + 2 := by omega
  have sum : (r:ℝ) + p = d + 2 := by exact_mod_cast total
  refine ⟨p,r,k,n,total,?_,by omega,by omega,lower,limit,
    size,hk,np,nl,by positivity,height,tiny,?_⟩
  · linarith only [bound,sum,Nat.cast_nonneg (α := ℝ) p]
  · have eq : (10:ℝ)^(-13:ℤ)*w^2 = gain w := by
      rw [gain,show (10:ℝ)^(-13:ℤ) = 1/10000000000000 by norm_num]
      ring
    rw [eq]
    linarith only [lower,mul_le_mul_of_nonneg_right low.le dn,Nat.cast_nonneg (α := ℝ) p]

theorem palette_scale {ν : ℝ} (np : 0 < ν) (nl : ν ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ c →
      ∃ (γ : ℝ) (j : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 2 ≤ j ∧ Reserve.share j = γ/4 ∧
        ∃ D : ℕ, ∀ d ≥ D, ∃ p r k n : ℕ, r + p = d + 2 ∧
          (1 - gain w/2)*d ≤ (r:ℝ) ∧ d ≤ 2*r ∧ r ≤ d ∧
          γ*d ≤ p ∧ (p:ℝ) ≤ d/100 ∧ Kempe.Scale p d k n (w^2) ν (tailTheta w) :=
  palette_for np nl (4*85^4) le_rfl

end
end TotalColoring.Flow
