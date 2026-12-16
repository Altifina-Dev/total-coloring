import MultiFinal.Structure

/-! Scale comparisons for the small exterior sets in Lemma 14.8. -/

namespace MultiTotal.FinalStep

structure Scale (μ p D : ℕ) (θ θ₁ γ d₀ : ℝ) : Prop where
  pos : 1 ≤ μ
  small : θ ≤ 1/100
  room : 4 ≤ θ*p
  cut : 4*θ*p ≤ (1/(10*(μ:ℝ)))*p/8
  spare : 4*θ*p ≤ (p:ℝ)/10
  pad : 4*((μ:ℝ)+1)*θ*p ≤ 0.8*d₀
  ext : 4*((μ:ℝ)+1)*θ*p ≤ θ₁*p/20
  tiny : (1/(10*(μ:ℝ)))*p/100 ≤ (p:ℝ)-p/10

theorem Scale.of_bounds {μ p D : ℕ} {θ θ₁ γ d₀ : ℝ}
    (pos : 1 ≤ μ) (tp : 0 < θ₁) (tl : θ₁ ≤ 1) (eq : θ = θ₁/(10^5*(μ:ℝ)))
    (room : 4 ≤ θ*p) (pl : (p:ℝ) ≤ 2*γ*D) (dl : γ*D/5 ≤ d₀) :
    Scale μ p D θ θ₁ γ d₀ := by
  have hm : (1:ℝ) ≤ μ := by exact_mod_cast pos
  have mp : (0:ℝ) < μ := by linarith only [hm]
  have hp := Nat.cast_nonneg (α := ℝ) p
  have tn : 0 ≤ θ := by rw [eq]; positivity
  have tm : θ*(μ:ℝ) = θ₁/10^5 := by rw [eq]; field_simp
  have th := (le_mul_of_one_le_right tn hm).trans_eq tm
  have ec : 4*((μ:ℝ)+1)*θ ≤ θ₁/20 := by linarith only [tm,th,tp]
  have ex : 4*((μ:ℝ)+1)*θ*p ≤ θ₁*p/20 := by
    linarith only [mul_le_mul_of_nonneg_right ec hp]
  refine ⟨pos,?_,room,?_,?_,?_,ex,?_⟩
  · linarith only [th,tl]
  · have c : 4*θ ≤ 1/(10*(μ:ℝ))/8 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [tm,tl]
    linarith only [mul_le_mul_of_nonneg_right c hp]
  · have s : 4*θ ≤ 1/10 := by linarith only [th,tl]
    linarith only [mul_le_mul_of_nonneg_right s hp]
  · linarith only [ex,mul_le_mul_of_nonneg_right tl hp,pl,dl]
  · have u : 1/(10*(μ:ℝ)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hm]
    linarith only [mul_le_mul_of_nonneg_right u hp,hp]

end MultiTotal.FinalStep
