import MultiRecolor.Host
import MultiSelected.Theorem

/-! Theorem 5.5 from a regular multigraph of
multiplicity at most two. The total discrepancy tolerance and the
transfer tolerance can be chosen after the dyadic reserve fraction. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_5 (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ κ : ℝ, 0 < δ → 0 < κ →
      ∃ z' τ cap L : ℝ, 0 < z' ∧ z' ≤ 1 ∧ 0 < τ ∧ 0 < cap ∧ 1 ≤ L ∧
      TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z)*z' ≤ δ/20 ∧
      (TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z))^2*(3*z') ≤ ((z^2)^2)/400 ∧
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
                X.PaintedHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L z' cap τ κ ν δ := by
  obtain ⟨z,j,zp,smallZ,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,b₀,bp,go₁⟩ :=
    exact_trials p hp a ρ ν (min c₀ (ν/800)) (by positivity) tiny rp narrow vp vl
  obtain ⟨small₀,small₁⟩ := le_min_iff.mp smallZ
  have mean : 2*(100*z) ≤ ν/4 := by linarith only [small₁]
  have gainP : 0 < gain z := by unfold gain; positivity
  have res : 0 < 4*share j := by linarith only [low,gainP]
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp
  obtain ⟨z',τ,cap,posZ,leZ,tau,capP,caple,row,room,budget,costZ⟩ :=
    Walk.tolerances (Holder.duration z) ((z^2)^2) (gain z) δ b₀ (by positivity) gainP dp bp
  obtain ⟨L,lp,tl,ts,av,light⟩ := large_return τ κ ν tau kp vp
  obtain ⟨γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,go⟩ :=
    go₁ z' τ cap κ posZ leZ tau capP caple kp row L lp tl ts av light
  refine ⟨z',τ,cap,L,posZ,leZ,tau,capP,lp,budget,costZ,γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,?_⟩
  intro N hN θ₁ pos smallθ tight
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  obtain ⟨n₁,small'⟩ := route_threshold N posZ
  refine ⟨max n₀ n₁,?_⟩
  intro n hn
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n (max_le_iff.mp hn).1
  have core : 4*(3*rate N n) ≤ 0.49*z' := by
    linarith only [(small' n (max_le_iff.mp hn).2).1,posZ]
  refine ⟨c,lam,rho,theta,cost,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  obtain ⟨D₁,prices⟩ := Walk.price_threshold M ν (by omega : 1 ≤ N) res hl
    (by positivity : 0 < (z^2)^2) dp tau.le posZ leZ room budget costZ
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,(ph.choose (by omega) rd core mean (prices D d₁)).recolor⟩

end
end MultiTotal.Graph
