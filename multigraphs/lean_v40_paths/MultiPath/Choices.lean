import MultiPath.Host
import MultiPath.SingleScale
import MultiPath.Window
import MultiCut.Threshold
import MultiBalance.Example

/-! Starting with a return target L, choose all the parameters up to
both families of weighted paths. The degree threshold
may depend on the whole sequence of extraction tolerances. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 3200000 in
theorem path_choices (p : ℕ) (hp : 1 ≤ p) (L : ℝ) (lp : 1 ≤ L)
    (δ τ cap : ℝ) (dp : 0 < δ) (dl : δ ≤ 1) (tau : 0 < τ) (capP : 0 < cap)
    (κ : ℝ) (kp : 0 < κ) :
    ∃ (z a ρ : ℝ) (j : ℕ), 0 < z ∧ a ≤ 1/10000 ∧ 100*z ≤ ρ ∧ ρ ≤ a/400 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∃ θ₁ : ℝ, 0 < θ₁ ∧ θ₁ ≤ protectionRate N/100 ∧ θ₁ ≤ ρ/100 ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M D₀ : ℕ,
          ∀ D ≥ D₀, ∃ k r : ℕ,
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
                X.PathHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L δ cap τ := by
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
  obtain ⟨H,posH,tail⟩ := Walk.stop_tail dp dl tau
  obtain ⟨γ₀,b,t₀,ε,ξ,gp₀,bp,tp,ep,xp,enough,fit,bd,xs,base,mass⟩ :=
    Walk.stop_window _ L H τ cap g (by linarith only [upper]) lp posH tau capP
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
  obtain ⟨n₁,small⟩ := route_threshold N
    (by positivity : 0 < min ε (min (γ₀ / (4*b)) δ))
  obtain ⟨n₂,ex⟩ := Stage.single_threshold N g ep kp
  refine ⟨θ₁,cp,cs,cr,max (max n₀ n₁) n₂,?_⟩
  intro n hn''
  obtain ⟨hn',hn₂⟩ := max_le_iff.mp hn''
  obtain ⟨one,two⟩ := ex n hn₂
  obtain ⟨K',extra⟩ := Filter.eventually_atTop.1 (Stage.single_scale g ep kp one two)
  obtain ⟨c,lam,rho,theta,pn,ng,cost,pp,ps,thin,budget⟩ := cut n (max_le_iff.mp hn').1
  obtain ⟨room₀,sm⟩ := small n (max_le_iff.mp hn').2
  obtain ⟨room,hb₀,hd₀⟩ := (show 72*(3*rate N n) ≤ ε ∧
      72*(3*rate N n) ≤ γ₀/(4*b) ∧ 72*(3*rate N n) ≤ δ by
    simpa only [le_min_iff] using room₀)
  have occ : 40 * b * (3*rate N n) < γ₀ / 4 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*b)).mp hb₀,gp₀]
  have core : 4 * (3*rate N n) ≤ 0.49 * δ := by linarith only [hd₀,dp]
  refine ⟨c,lam,rho,theta,?_⟩
  intro α pos
  obtain ⟨J,jmin,β,bpos,bs,M,K,go⟩ :=
    path_host pn hn α pos c z a γ₀ (weightThreshold z) (protectionRate N)
      ng zp (by linarith only [narrow,width,zp]) tiny lam.le (by rw [rho]; exact width)
      cost hl cube sq j p hj hp pp ps (by rw [theta]; exact cp) area.le
      upper thin budget ε ep room sm L b t₀ (by linarith only [lp]) bp tp gp₀ window enough fit bd size
      δ τ cap ξ H dp dl tau capP xp xs base mass occ core tail
  refine ⟨J,jmin,β,bpos,bs,M,max K K',?_⟩
  intro D hd'
  obtain ⟨hd,hk⟩ := max_le_iff.mp hd'
  obtain ⟨k,r,fit,least,lt,split,rd,half,host⟩ := go D hd
  refine ⟨k,r,fit,least,lt,split,?_,rd,half,extra D hk,host⟩
  have eq : (r:ℝ) + ((2^k:ℕ):ℝ) = D + 2 := by exact_mod_cast split
  linarith only [lt,eq,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg (α := ℝ) D)]

end
end MultiTotal.Graph
