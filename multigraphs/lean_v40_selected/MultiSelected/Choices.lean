import MultiSelected.Rounds
import MultiTransfer.Theorem

/-! Claim 10.2 and Claim 10.3 starting from a regular multigraph of
multiplicity at most two, including the minimum round count. The upper bound on the entry constant is
chosen before the walk length and before the input degree. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem exact_trials (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ δ τ cap κ : ℝ, 0 < δ → δ ≤ 1 → 0 < τ → 0 < cap → cap ≤ b₀ → 0 < κ → τ+5*cap ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ L → 2048*10^8/L ≤ 1/100 → 100*(2048*10^8/L) ≤ κ →
        200*(2048*10^8/L) ≤ τ → 64*(2048*10^8/L) ≤ ν →
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3 ≤ N ∧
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
                X.RoundHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L δ cap τ κ ν := by
  obtain ⟨c₁,cp,base⟩ := TotalColoring.Flow.tail_small vp vl
  obtain ⟨z,j,zp,smallZ,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,go₁⟩ :=
    theorem_5_4 p hp a ρ ν (min c₀ c₁) (by positivity) tiny rp narrow vp
  obtain ⟨small₀,small₁⟩ := le_min_iff.mp smallZ
  obtain ⟨b₀,bp,capPrice⟩ := Holder.paper_prices (base z zp small₁)
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,b₀,bp,?_⟩
  intro δ τ cap κ dp dl tau capP caple kp row L lp tl ts av light
  obtain ⟨D₁,prices⟩ := capPrice cap capP caple
  obtain ⟨γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,go⟩ :=
    go₁ δ τ cap κ dp dl tau capP kp row L lp tl ts av light
  refine ⟨γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,?_⟩
  intro N hN θ₁ pos smallθ tight
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  refine ⟨n₀,?_⟩
  intro n hn
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n hn
  refine ⟨c,lam,rho,theta,cost,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,ph.rounds cost (prices D d₁) pal rd tau.le row⟩

end
end MultiTotal.Graph
