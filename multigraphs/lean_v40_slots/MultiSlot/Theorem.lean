import MultiSlot.Tight
import MultiSlot.PairedScale
import MultiInc.Theorem

/-! Theorem 5.7. The degree threshold absorbs the slot and
placement bounds before the input graph is chosen. -/

namespace MultiTotal.Graph

open Slots Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_7 (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (light : ν = a/4/20)
    (row : 10^9*a*((charge:ℝ)+10) ≤ 1) :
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
        6*(3*rate N n) ≤ (c.θ/100000)*(4*share j) ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M : ℕ, ∀ q : ℕ → ℝ,
          (∀ i, 3 ≤ i → i ≤ J → ((N:ℝ)+3)*α i < q i/100) → ∃ D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            Stage.Large (2^k) D N M j c.θ (3*rate N n) (protectionRate N) β ∧
            Slots.Scale D (2^k) a z c.lam c.ρ ν c.θ (3*rate N n) ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                ∃ A f, X.LateColors c (2^k) r ν q A f ∧ ∃ v u, X.TargetColors c A f v u := by
  have pos : 0 < a := by linarith only [narrow,rp]
  have vp : 0 < ν := by rw [light]; positivity
  have vl : ν ≤ 1 := by linarith only [light,tiny]
  have gp : 0 < (charge:ℝ) := Nat.cast_pos.mpr (by decide)
  let cut := (a/4)^2 / (4*10^9*(charge:ℝ))
  have cp : 0 < cut := by unfold cut; positivity
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    theorem_5_6 p hp a ρ ν (min c₀ cut) (lt_min small cp) tiny rp narrow vp vl
  have lim : Owners.Limits a charge z (a/4) ρ ν :=
    ⟨pos,tiny,gp.le,row,rfl,light,by linarith only [narrow],zp.le,width,
      (le_div_iff₀' (by positivity)).mp (le_min_iff.mp small₀).2⟩
  refine ⟨z,j,zp,(le_min_iff.mp small₀).1,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp signed
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp signed
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ positive upper tight degree
  obtain ⟨n₀,f⟩ := go N hN θ₁ positive upper tight degree
  have res : 0 < 4*share j := by unfold share; positivity
  have ts : 2*θ₁ ≤ a := by linarith only [tight,narrow,rp]
  obtain ⟨n₁,prep⟩ := Slots.scale_eventually N lim zp positive ts res
  refine ⟨max n₀ n₁,?_⟩
  intro n hn
  obtain ⟨first,last⟩ := max_le_iff.mp hn
  obtain ⟨c,lam,rho,theta,cost,thin,np,quota,g⟩ := f n first
  obtain ⟨D₁,scales⟩ := prep n last
  refine ⟨c,lam,rho,theta,cost,thin,np,quota,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,h⟩ := g α ap
  refine ⟨J,jmin,β,bpos,bs,M,?_⟩
  intro q apart
  obtain ⟨D₀,ok⟩ := h q apart
  refine ⟨max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,large,extra,host⟩ := ok D d₀
  have sc : Slots.Scale D (2^k) a z c.lam c.ρ ν c.θ (3*rate N n) := by
    rw [lam,rho,theta]
    exact scales D d₁ _ fit
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,large,sc,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,A,f,late⟩ := host G reg mu
  exact ⟨X,hc,A,f,late,X.target_colors c hc reg sc late split⟩

end
end MultiTotal.Graph
