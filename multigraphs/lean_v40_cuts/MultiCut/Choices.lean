import MultiCut.Host
import MultiCut.Budget
import MultiCut.Threshold
import MultiBalance.Example

/-! Starting with a return target L, choose all the parameters up to
the path allocation for the ordinary misses. The degree threshold
may depend on the whole sequence of extraction tolerances. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 2600000 in
theorem route_choices (p : ℕ) (hp : 1 ≤ p) (L : ℝ) (lp : 1 ≤ L) :
    ∃ (z a ρ : ℝ) (j : ℕ), 0 < z ∧ a ≤ 1/10000 ∧ 100*z ≤ ρ ∧ ρ ≤ a/400 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∃ θ₁ : ℝ, 0 < θ₁ ∧ θ₁ ≤ protectionRate N/100 ∧ θ₁ ≤ ρ/100 ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ D₀ : ℕ,
          ∀ D ≥ D₀, ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.RoutedHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β)
                  (protectionRate N) (3*rate N n) ε L := by
  obtain ⟨z,a,ρ,zp,tiny,width,narrow,hl,cube,sq⟩ := initial_constants
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by
    have le : z ≤ 1 := by linarith only [width,narrow,tiny]
    have zz := pow_le_pow_left₀ zp.le le 2
    unfold gain
    linarith only [zz]
  obtain ⟨j,hj,low,high⟩ := Stage.dyadic_fraction (gain z) gp gl
  have g : 0 < 4*share j := by linarith only [gp,low]
  obtain ⟨A,hA⟩ := exists_nat_gt (8/(4*share j))
  have upper : 4*share j ≤ 1/4 := by linarith only [high,gl]
  obtain ⟨γ₀,b,t₀,ε,gp₀,bp,tp,ep,enough,fit,bd⟩ :=
    Stage.route_budget _ L g (by linarith only [upper]) lp
  obtain ⟨B,hB⟩ := exists_nat_gt (1.9*b)
  obtain ⟨C,hC⟩ := exists_nat_gt (10 * (1+L) * (20 + 30/(4*share j)) / (4*share j))
  refine ⟨z,a,ρ,j,zp,tiny,width,narrow,hj,low,high,γ₀,b,t₀,ε,max (max 3 A) (max B C),
    gp₀,bp,tp,ep,?_⟩
  intro N hN
  obtain ⟨⟨hn,ha⟩,hb,hc⟩ := (show (3 ≤ N ∧ A ≤ N) ∧ B ≤ N ∧ C ≤ N by omega)
  have area := (div_lt_iff₀ g).mp (hA.trans_le (Nat.cast_le.mpr ha))
  have window := hB.le.trans (Nat.cast_le.mpr hb)
  have size := hC.le.trans (Nat.cast_le.mpr hc)
  let θ₁ := min (protectionRate N/100) (ρ/100)
  have cp : 0 < θ₁ := by
    have pr : 0 < ρ := by linarith only [width,zp]
    have pn : 0 < N := by omega
    unfold θ₁ protectionRate
    positivity
  have cs : θ₁ ≤ protectionRate N/100 := min_le_left _ _
  have cr : θ₁ ≤ ρ/100 := min_le_right _ _
  obtain ⟨n₀,cut⟩ := paper_cutoffs z a ρ θ₁ (4*share j) γ₀ N zp tiny width narrow
    hn g gp₀ cp cs cr
  obtain ⟨n₁,small⟩ := route_threshold N ep
  refine ⟨θ₁,cp,cs,cr,max n₀ n₁,?_⟩
  intro n hn'
  obtain ⟨c,lam,rho,theta,pn,ng,cost,pp,ps,thin,budget⟩ := cut n (max_le_iff.mp hn').1
  obtain ⟨room,sm⟩ := small n (max_le_iff.mp hn').2
  refine ⟨c,lam,rho,theta,?_⟩
  intro α pos
  obtain ⟨J,jmin,β,bpos,bs,K,go⟩ :=
    route_host pn hn α pos c z a γ₀ (weightThreshold z) (protectionRate N)
      ng zp (by linarith only [narrow,width,zp]) tiny lam.le (by rw [rho]; exact width)
      cost hl cube sq j p hj hp pp ps (by rw [theta]; exact cp) area.le
      upper thin budget ε ep room sm L b t₀ (by linarith only [lp]) bp tp gp₀ window enough fit bd size
  refine ⟨J,jmin,β,bpos,bs,K,?_⟩
  intro D hd
  obtain ⟨k,r,fit,least,lt,split,rd,half,host⟩ := go D hd
  refine ⟨k,r,fit,least,lt,split,?_,rd,half,host⟩
  have eq : (r:ℝ) + ((2^k:ℕ):ℝ) = D + 2 := by exact_mod_cast split
  linarith only [lt,eq,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg (α := ℝ) D)]

end
end MultiTotal.Graph
