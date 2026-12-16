import MultiSurvive.Theorem
import MultiInc.Fresh

/-! Theorem 5.6 with one choice of the early and late colors.
The degree threshold absorbs the number of final binary rounds
after the choice of the constants and before the input graph. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_6 (p : ℕ) (hp : 1 ≤ p)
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
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                ∃ A f, X.LateColors c (2^k) r ν q A f := by
  obtain ⟨cut,pos,limit⟩ := Bits.scale_cutoff (4*85^4) le_rfl vp vl
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    lemma_11_1 p hp a ρ ν (min c₀ cut) (lt_min small pos) tiny rp narrow vp vl
  obtain ⟨D₁,ready⟩ := limit z zp (le_min_iff.mp small₀).2 _ low
  refine ⟨z,j,zp,(le_min_iff.mp small₀).1,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp signed
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp signed
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ positive upper tight degree
  obtain ⟨n₀,f⟩ := go N hN θ₁ positive upper tight degree
  have res : 0 < 4*share j := by unfold share; positivity
  have rat : 0 < (θ₁/100000)*(4*share j)/6 := by positivity
  obtain ⟨B,hB⟩ := exists_nat_ge (3*(N:ℝ)/((θ₁/100000)*(4*share j)/6))
  obtain ⟨B',hb'⟩ := Stage.incidence_costs N zp res
  refine ⟨max (max n₀ (max B 1)) B',?_⟩
  intro n hn
  obtain ⟨first,last⟩ := max_le_iff.mp hn
  obtain ⟨hn₀,rest⟩ := max_le_iff.mp first
  obtain ⟨hb,nn⟩ := max_le_iff.mp rest
  obtain ⟨c,lam,rho,theta,cost,thin,np,g⟩ := f n hn₀
  have quota : 3*rate N n ≤ (θ₁/100000)*(4*share j)/6 := by
    have le := (div_le_iff₀' rat).mp (hB.trans (Nat.cast_le.mpr hb))
    unfold rate
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr nn)]
    exact le
  refine ⟨c,lam,rho,theta,cost,thin,np,by rw [theta]; linarith only [quota],?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  have np' : 0 < N := by omega
  have ep : 0 < 3*rate N n := by unfold rate; positivity
  have tp : 0 < protectionRate N := by unfold protectionRate; positivity
  have cp : 0 < c.θ := theta.symm ▸ positive
  have cl : c.θ ≤ 1 := by linarith only [theta,tight,narrow,tiny]
  have gl : gain z ≤ 1 := by unfold gain; linarith only [zle]
  obtain ⟨D₂,large⟩ := Stage.large_eventually N M j (by omega) cp cl
    (by linarith only [gl,high]) ep thin tp bpos bs
  refine ⟨J,jmin,β,bpos,bs,M,?_⟩
  intro q apart
  obtain ⟨D₃,pay⟩ := hb' n last np' J q α apart (fun i hi _ => ap i hi)
  refine ⟨max (max D₀ (max D₁ D₂)) D₃,?_⟩
  intro D highD
  obtain ⟨big,d₃⟩ := max_le_iff.mp highD
  obtain ⟨d₀,more⟩ := max_le_iff.mp big
  obtain ⟨d₁,d₂⟩ := max_le_iff.mp more
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  obtain ⟨w,params⟩ := ready D d₁ k fit
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,large D d₂ k fit lt.le,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  have four : (4:ℝ) ≤ D := size.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) zle)
  exact ⟨X,hc,ph.late hc reg mu cost split half (large D d₂ k fit lt.le) (by
    rw [theta]
    linarith only [quota]) (by rw [theta]; exact degree) signed params (pay D d₃) np
    (by exact_mod_cast four)⟩

end
end MultiTotal.Graph
