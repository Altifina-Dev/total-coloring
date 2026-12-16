import MultiResidual.Uniform

/-! The quantitative hypotheses for the early coloring can
be satisfied simultaneously. Each interval is available for
further restrictions in the later stages of Section 14. -/

namespace MultiTotal.Residual

open Filter Graph Graph.Selection TotalColoring.Flow
noncomputable section

variable {μ : ℕ} {c₀ lam ρ w q ν κ δ z₀ : ℝ}

theorem early_interval (mp : 4 ≤ μ) (cut : CutoffBounds μ q c₀ lam ρ w)
    (menu : TailBase w q ν) (kp : 0 < κ) (cap : κ*(1/(10*(μ:ℝ))) ≤ 1) (dp : 0 < δ)
    (zp : 0 < z₀) (wide : 40*z₀ ≤ Graph.gain w/4) (bags : 2*z₀ < 3/(32*(μ:ℝ))) :
    ∃ (N₀ j₀ : ℕ) (T k : ℝ), 0 < T ∧ 0 < k ∧ T ≤ ρ ∧
      2*T ≤ 1/(10*(μ:ℝ))*(20*z₀)/100 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ j : ℕ, j₀ ≤ j →
      ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ b : ℝ, 0 < b → b ≤ B → ∃ E : ℝ, 0 < E ∧
      ∀ η : ℝ, 0 < η → η ≤ E → Uniform μ N j c₀ lam ρ w q ν κ δ z₀ θ b η k := by
  have pos : 0 < μ := by omega
  obtain ⟨τ,τ₁,z,L,H,A,n,k,ε,h⟩ := walk_choices pos menu kp cap dp zp wide
  obtain ⟨N₀,j₀,T,tp,prep⟩ := h.prepare bags
  have rp : 0 < ρ := lt_of_lt_of_le (mul_pos (by norm_num) cut.wp) cut.width
  let t := min T (min ρ (1/(10*(μ:ℝ))*(20*z₀)/100/2))
  have lim : t ≤ T ∧ t ≤ ρ ∧ t ≤ 1/(10*(μ:ℝ))*(20*z₀)/100/2 := by
    rw [← le_min_iff,← le_min_iff]
  refine ⟨N₀,j₀,t,k,by unfold t; positivity,h.kp,lim.2.1,by linarith only [lim.2.2],?_⟩
  intro θ hp ht j hj
  obtain ⟨B,bp,step⟩ := prep j hj
  refine ⟨B,bp,?_⟩
  intro N hn b posb bound
  obtain ⟨E,ep,finish⟩ := step N hn θ hp (ht.trans lim.1) b posb bound
  refine ⟨E,ep,?_⟩
  intro η pe he
  exact uniform cut mp (ht.trans lim.2.1) h.kp (by linarith only [ht,lim.2.2])
    (finish η pe he 0.0005 le_rfl)

theorem early_parameters (mp : 4 ≤ μ) :
  ∃ a : ℝ, 0 < a ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ a →
    ∃ l : ℝ, 0 < l ∧ ∀ lam : ℝ, 0 < lam → lam ≤ l →
      ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
        ∃ t : ℝ, 0 < t ∧ ∀ w : ℝ, 0 < w → w ≤ t →
        ∃ q : ℝ, CutoffBounds μ q c₀ lam ρ w ∧ TailBase w q ν ∧
        ∀ c : ℝ, 0 < c → ∃ z₀ : ℝ, 0 < z₀ ∧ z₀ < c ∧
        ∀ κ : ℝ, 0 < κ → κ*(1/(10*(μ:ℝ))) ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (N₀ j₀ : ℕ) (T k : ℝ), 0 < T ∧ 0 < k ∧ T ≤ ρ ∧
      2*T ≤ 1/(10*(μ:ℝ))*(20*z₀)/100 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ j : ℕ, j₀ ≤ j →
      ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ b : ℝ, 0 < b → b ≤ B → ∃ E : ℝ, 0 < E ∧
      ∀ η : ℝ, 0 < η → η ≤ E → Uniform μ N j c₀ lam ρ w q ν κ δ z₀ θ b η k := by
  obtain ⟨a,ap,first⟩ := cutoff_intervals mp (show (0:ℝ) < 1 by norm_num)
  refine ⟨a,ap,?_⟩
  intro c₀ cp cl
  obtain ⟨l,lp,second⟩ := first c₀ cp cl
  refine ⟨l,lp,?_⟩
  intro lam hp hl
  obtain ⟨s,sp,third⟩ := second lam hp hl
  refine ⟨s,sp,?_⟩
  intro ρ rp rl ν vp vl
  obtain ⟨t,tp,last⟩ := third ρ rp rl
  obtain ⟨u,up,menu⟩ := tail_small vp vl
  refine ⟨min t u,lt_min tp up,?_⟩
  intro w wp bound
  obtain ⟨ht,hu⟩ := le_min_iff.mp bound
  have h := last w wp ht
  have m := menu w wp hu
  have cut : CutoffBounds μ (tailTheta w) c₀ lam ρ w :=
    ⟨m.ht,wp,h.scale,h.small,h.lam,h.order,h.width,m.tiny,m.beta,h.pairs,h.degree,h.init,h.unit⟩
  refine ⟨_,cut,m,?_⟩
  intro c hc
  obtain ⟨z₀,zp,zl,wide,bags⟩ := reserve_choice (show 0 < μ by omega) wp hc
  exact ⟨z₀,zp,zl,fun _ kp cap _ dp => early_interval mp cut m kp cap dp zp wide bags⟩

end
end MultiTotal.Residual
