import MultiLate.Host
import MultiRecolor.Theorem

/-! A single graph-level entry point to the uncolored graph estimates.
The final degree bound is increased after the walk length is fixed. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def LateHost (c : Cutoffs N n) (p j r h m : ℕ) (t η ε L κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.LateInput G P B p j r h m c.θ η t ε L κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem PaintedHost.late (ph : X.PaintedHost c j r h m t η ε L z cap τ κ ν δ)
    (sc : Stage.LateScale D N m (4*TotalColoring.Reserve.share j) η t)
    (pal : 3*(D:ℝ)/4 ≤ r) (split : p+r=D+2) (room : (p:ℝ) ≤ 2*(4*TotalColoring.Reserve.share j)*D) :
    X.LateHost c p j r h m t η ε L κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.late host sc pal split room⟩

end
end MultiTotal.Graph.Extraction

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem after_early (p : ℕ) (hp : 1 ≤ p)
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
                X.LateHost c (2^k) j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L κ ν δ := by
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    theorem_5_5 p hp a ρ ν c₀ small tiny rp narrow vp vl
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by unfold gain; linarith only [zle]
  have res : 0 < 4*share j := by linarith only [low,gp]
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ pos smallθ tight
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  refine ⟨max n₀ 1,?_⟩
  intro n hn
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n (max_le_iff.mp hn).1
  refine ⟨c,lam,rho,theta,cost,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  have nn : 0 < n := (max_le_iff.mp hn).2
  have np' : 0 < N := by omega
  have ep : 0 < 3*rate N n := by unfold rate; positivity
  have tp : 0 < protectionRate N := by unfold protectionRate; positivity
  obtain ⟨D₁,price⟩ := Stage.late_scale N M res ep tp
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  have lowr : 3*(D:ℝ)/4 ≤ r := by
    linarith only [pal,mul_le_mul_of_nonneg_right gl (Nat.cast_nonneg D)]
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,ph.late (price D d₁) lowr ((Nat.add_comm _ _).trans split) lt.le⟩

end
end MultiTotal.Graph
