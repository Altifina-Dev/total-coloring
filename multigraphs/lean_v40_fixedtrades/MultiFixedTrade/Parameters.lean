import MultiFixedTrade.PaletteEarly
import MultiFixedTrade.Uniform

/-! Parameters for the kept-edge coloring after all exchanges.
The small incidence allowance is fixed before the extraction
thresholds and before the order of the graph is known. -/

namespace MultiTotal.FixedTrade

open Graph TotalColoring.Flow

set_option maxHeartbeats 1300000 in
theorem parameters {μ : ℕ} (mp : 4 ≤ μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ a →
    ∃ u : ℝ, 0 < u ∧ ∀ lam : ℝ, 0 < lam → lam ≤ u →
    ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ c : ℝ, 0 < c →
    ∃ t : ℝ, 0 < t ∧ ∀ w : ℝ, 0 < w → w ≤ t →
      Residual.CutoffBounds μ (tailTheta w) c₀ lam ρ w ∧
    ∃ z : ℝ, 0 < z ∧ z < c ∧ 20*z ≤ 1/2 ∧ 2*(20*z) < fixedScale μ/4 ∧
    ∃ (N₀ j₀ : ℕ) (T k κ δ : ℝ), 0 < T ∧ 0 < k ∧ T ≤ ρ ∧ T ≤ 20*z ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ j : ℕ, j₀ ≤ j →
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ b : ℝ, 0 < b → b ≤ B → ∃ E : ℝ, 0 < E ∧
    ∀ η : ℝ, 0 < η → η ≤ E →
      Uniform μ N j c₀ lam ρ w (tailTheta w) ν κ δ z θ (θ/(10^5*(μ:ℝ))) b η k := by
  obtain ⟨a,ap,start⟩ := palette_parameters mp
  refine ⟨a,ap,?_⟩
  intro c₀ cp cl
  obtain ⟨u,up,next₁⟩ := start _ cp cl
  refine ⟨u,up,?_⟩
  intro lam lp ll
  obtain ⟨s,sp,next₂⟩ := next₁ _ lp ll
  refine ⟨s,sp,?_⟩
  intro ρ rp rl ν vp vl c hc
  obtain ⟨l,t,hl,ht,next₃⟩ := next₂ _ rp rl _ vp vl _ hc
  refine ⟨t,ht,?_⟩
  intro w wp wl
  obtain ⟨cut,_,z,zp,zl,gl,small,palette,start₀⟩ := next₃ _ wp wl
  let e := 20*z/100000
  have ep : 0 < e := by unfold e; positivity
  have bound : e*(1/(10*(μ:ℝ))) ≤ 1 := by
    have le := mul_le_mul_of_nonneg_left (fixedScale_bounds mp).2.1 ep.le
    change e * fixedScale μ ≤ 1
    unfold e at *
    linarith only [gl,le]
  obtain ⟨N₀,j₀,T,k,tp,kp,tl,base,choose⟩ := start₀ _ ep bound _ ep
  refine ⟨cut,z,zp,zl,gl,small,max N₀ 3,j₀,min T (20*z),k,e,e,by positivity,kp,
    (min_le_left _ _).trans tl,min_le_right _ _,?_⟩
  intro θ hp le j hj
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp le
  have room : 2*θ ≤ fixedScale μ*(20*z)/100 := by
    unfold fixedScale
    linarith only [base,h₁]
  obtain ⟨B,hB,step⟩ := choose _ hp h₁ _ hj
  have pos : 0 < μ := by omega
  let θ₂ := θ/(10^5*(μ:ℝ))
  have tpos : 0 < θ₂ := by unfold θ₂; positivity
  refine ⟨min B (θ₂*(20*z)/((μ:ℝ)+1)),by positivity,?_⟩
  intro N hn b bp hb
  obtain ⟨hn₀,np⟩ := max_le_iff.mp hn
  obtain ⟨b₁,b₂⟩ := le_min_iff.mp hb
  obtain ⟨E,hE,last⟩ := step _ hn₀ _ bp b₁
  let boundη := min E (min 1 (min ((20*z)^4/10^12) (min (b/4)
    (min ((b*(20*z)/10000)^2) ((b*θ/(10^5*(μ:ℝ)))^2)))))
  refine ⟨boundη,by unfold boundη; positivity,?_⟩
  intro η positive low
  simp only [boundη,le_min_iff] at low
  obtain ⟨e₁,el,tiny,ratio,pay,root⟩ := low
  have cap : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b := by
    have le := Real.sqrt_le_iff.mpr ⟨by positivity,root⟩
    rw [div_le_iff₀ hp]
    exact (le_div_iff₀' (by positivity)).mp le
  have fee : e+4*e ≤ 20*z/10000 := by
    unfold e
    linarith only [zp]
  exact uniform (last _ positive e₁) cut palette hl mp np zp gl small hp
    (by linarith only [h₂,gl]) room rfl positive tiny (by linarith only [ratio])
    pay ((le_div_iff₀' (by positivity)).mp b₂) fee el cap

end MultiTotal.FixedTrade
