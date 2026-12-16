import MultiFixedTrade.Palette

/-! Simultaneous parameters for the early construction and the late
division. The ceiling on the reserve fraction is fixed before w.
The palette depth is independent of every later choice. -/

namespace MultiTotal.FixedTrade

open Graph Residual TotalColoring.Flow

theorem palette_parameters {μ : ℕ} (mp : 4 ≤ μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ a →
    ∃ u : ℝ, 0 < u ∧ ∀ lam : ℝ, 0 < lam → lam ≤ u →
    ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ c : ℝ, 0 < c →
    ∃ (l : ℕ) (t : ℝ), 1 ≤ l ∧ 0 < t ∧ ∀ w : ℝ, 0 < w → w ≤ t →
      CutoffBounds μ (tailTheta w) c₀ lam ρ w ∧ TailBase w (tailTheta w) ν ∧
    ∃ z : ℝ, 0 < z ∧ z < c ∧ 20*z ≤ 1/2 ∧ 2*(20*z) < fixedScale μ/4 ∧
      Palette w (tailTheta w) ν z l ∧
    ∀ κ : ℝ, 0 < κ → κ*(1/(10*(μ:ℝ))) ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (N₀ j₀ : ℕ) (T k : ℝ), 0 < T ∧ 0 < k ∧ T ≤ ρ ∧
      2*T ≤ 1/(10*(μ:ℝ))*(20*z)/100 ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ j : ℕ, j₀ ≤ j →
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ b : ℝ, 0 < b → b ≤ B → ∃ E : ℝ, 0 < E ∧
    ∀ η : ℝ, 0 < η → η ≤ E →
      Uniform μ N j c₀ lam ρ w (tailTheta w) ν κ δ z θ b η k := by
  obtain ⟨a,ap,first⟩ := cutoff_intervals mp (show (0:ℝ) < 1 by norm_num)
  refine ⟨a,ap,?_⟩
  intro c₀ cp cl
  obtain ⟨u,up,second⟩ := first c₀ cp cl
  refine ⟨u,up,?_⟩
  intro lam lp ll
  obtain ⟨s,sp,third⟩ := second lam lp ll
  refine ⟨s,sp,?_⟩
  intro ρ rp rl ν vp vl c hc
  obtain ⟨a₁,ha,base⟩ := third ρ rp rl
  obtain ⟨a₂,hb,menu⟩ := tail_small vp vl
  obtain ⟨l,hl,a₃,hd,scale⟩ := FixedTrade.palette_small vp vl
  have pos := (fixedScale_bounds mp).1
  refine ⟨l,min a₁ (min a₂ (min a₃ (min c (fixedScale μ)))),hl,by positivity,?_⟩
  intro w wp bound
  simp only [le_min_iff] at bound
  obtain ⟨wa,wb,wd,wc,wt⟩ := bound
  have h := base w wp wa
  have m := menu w wp wb
  have cut : CutoffBounds μ (tailTheta w) c₀ lam ρ w :=
    ⟨m.ht,wp,h.scale,h.small,h.lam,h.order,h.width,m.tiny,m.beta,h.pairs,h.degree,h.init,h.unit⟩
  obtain ⟨z,zp,zl,rate,wide,bags,gl,small⟩ := FixedTrade.palette_reserve mp wp wc wt
  exact ⟨cut,m,z,zp,zl,gl,small,scale w wp wd z rate,
    fun _ kp cap _ dp => early_interval mp cut m kp cap dp zp wide bags⟩

end MultiTotal.FixedTrade
