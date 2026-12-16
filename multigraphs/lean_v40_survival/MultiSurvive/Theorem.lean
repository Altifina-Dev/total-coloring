import MultiSurvive.Complete

/-! Lemma 11.1 following Theorems 5.1–5.5. The constants for
the signed estimate are chosen before the extraction. The degree
threshold can then absorb all reserve and rounding errors. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem lemma_11_1 (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ κ : ℝ, 0 < δ → 0 < κ → κ + 4*δ ≤ (4*share j)/10000 →
      ∃ z' τ cap L : ℝ, 0 < z' ∧ z' ≤ 1 ∧ 0 < τ ∧ 0 < cap ∧ 1 ≤ L ∧
      TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z)*z' ≤ δ/20 ∧
      (TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z))^2*(3*z') ≤ ((z^2)^2)/400 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        400*θ₁ < 4*share j →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3*rate N n ≤ (4*share j)^4/10^12 ∧ 3 ≤ N ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.ColoredHost c (2^k) j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L κ ν δ := by
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    after_early_with_split p hp a ρ ν c₀ small tiny rp narrow vp vl
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by unfold gain; linarith only [zle]
  have res : 0 < 4*share j := by linarith only [low,gp]
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp signed
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ pos smallθ tight degree
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  have rat : 0 < (4*share j)^4/10^12 := by positivity
  obtain ⟨B,hB⟩ := exists_nat_ge (3*(N:ℝ)/((4*share j)^4/10^12))
  refine ⟨max n₀ (max B 1),?_⟩
  intro n hn
  obtain ⟨hn₀,rest⟩ := max_le_iff.mp hn
  obtain ⟨hb,nn⟩ := max_le_iff.mp rest
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n hn₀
  have thin : 3*rate N n ≤ (4*share j)^4/10^12 := by
    have le := (div_le_iff₀' rat).mp (hB.trans (Nat.cast_le.mpr hb))
    unfold rate
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr nn)]
    exact le
  refine ⟨c,lam,rho,theta,cost,thin,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  have np' : 0 < N := by omega
  have ep : 0 < 3*rate N n := by unfold rate; positivity
  have tp : 0 < protectionRate N := by unfold protectionRate; positivity
  have cp : 0 < c.θ := theta.symm ▸ pos
  have cl : c.θ ≤ 1 := by linarith only [theta,tight,narrow,tiny]
  obtain ⟨D₁,ready⟩ := Stage.large_eventually N M j (by omega) cp cl
    (by linarith only [gl,high]) ep thin tp bpos bs
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,ph.complete hc reg (ready D d₁ k fit lt.le) ((Nat.add_comm _ _).trans split)
    (by rwa [theta]) signed⟩

end
end MultiTotal.Graph
