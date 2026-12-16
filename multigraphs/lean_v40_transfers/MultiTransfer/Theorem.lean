import MultiTransfer.Choices
import MultiTransfer.Local

/-! Theorem 5.4 with the threshold, gain and reserve fraction fixed
before the transfer allowances. This form permits further upper bounds
on the tolerances in the next step. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem transfer_seed (ρ ν : ℝ) (rp : 0 < ρ) (vp : 0 < ν) (rl : ρ ≤ 1) :
    ∃ z : ℝ, 0 < z ∧ 100*z ≤ ρ ∧ 0 < weightThreshold z ∧
      100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 := by
  obtain ⟨z,_,_,zp,_,_,_,hl,cube,sq,b,tiny⟩ :=
    transfer_constants (min ρ ν) (by positivity)
  have br := b.trans (min_le_left _ _)
  have cut : weightThreshold z ≤ 1 := by linarith only [br,rl]
  have lt : (weightThreshold z)^3 ≤ weightThreshold z := by
    have le : (weightThreshold z)^2 ≤ weightThreshold z := by nlinarith only [hl,cut]
    nlinarith only [le, mul_le_mul_of_nonneg_right le hl.le]
  exact ⟨z,zp,by linarith only [cube,lt,br,rp],hl,cube,sq,b.trans (min_le_right _ _),
    tiny.trans (pow_le_pow_left₀ (by positivity) (min_le_right _ _) _)⟩

set_option maxHeartbeats 6000000 in
theorem theorem_5_4 (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ τ cap κ : ℝ, 0 < δ → δ ≤ 1 → 0 < τ → 0 < cap → 0 < κ → τ+5*cap ≤ 1/2 →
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
                X.LocalHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L δ cap τ κ ν := by
  obtain ⟨z,zp,width₀,hl,cube,sq,baseV,tinyV⟩ :=
    transfer_seed (min ρ c₀) ν (by positivity) vp
      ((min_le_left _ _).trans (by linarith only [tiny,narrow]))
  obtain ⟨width,control⟩ := le_min_iff.mp width₀
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by
    have le : z ≤ 1 := by linarith only [width,narrow,tiny]
    have zz := pow_le_pow_left₀ zp.le le 2
    unfold gain
    linarith only [zz]
  obtain ⟨j,hj,low,high⟩ := Stage.dyadic_fraction (gain z) gp gl
  have zle : z^2 ≤ 1 := by
    have bound := pow_le_pow_left₀ zp.le (show z ≤ 1 by linarith only [width,narrow,tiny]) 2
    simpa only [one_pow] using bound
  refine ⟨z,j,zp,by linarith only [control,zp],width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ τ cap κ dp dl tau capP kp row L lp tl ts av light
  have lp' : 0 < L := by linarith only [lp]
  have targets : Walk.Targets τ (2048*10^8/L) κ ν (weightThreshold z) (100*z) := by
    refine ⟨tau,by positivity,tl,ts,kp,av,hl,baseV,tinyV,?_⟩
    have le : 100*z ≤ 1 := by linarith only [width,narrow,tiny]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) le)
      (by norm_num)).trans light
  have g : 0 < 4*share j := by linarith only [gp,low]
  obtain ⟨A,hA⟩ := exists_nat_gt (8/(4*share j))
  have upper : 4*share j ≤ 1/4 := by linarith only [high,gl]
  obtain ⟨H,posH,tail⟩ := Walk.stop_tail dp dl tau
  obtain ⟨γ₀,b,t₀,ε,ξ,gp₀,bp,tp,ep,xp,enough,fit,bd,xs,base,mass⟩ :=
    Walk.stop_window _ L H τ cap g (by linarith only [upper]) lp posH tau capP
  obtain ⟨B,hB⟩ := exists_nat_gt (1.9*b)
  obtain ⟨C,hC⟩ := exists_nat_gt (10 * (1+L) * (20 + 30/(4*share j)) / (4*share j))
  refine ⟨γ₀,b,t₀,ε,max (max 3 A) (max B C),
    gp₀,bp,tp,ep,?_⟩
  intro N hN
  obtain ⟨⟨hn,ha⟩,hb,hc⟩ := (show (3 ≤ N ∧ A ≤ N) ∧ B ≤ N ∧ C ≤ N by omega)
  have area := (div_lt_iff₀ g).mp (hA.trans_le (Nat.cast_le.mpr ha))
  have window := hB.le.trans (Nat.cast_le.mpr hb)
  have size := hC.le.trans (Nat.cast_le.mpr hc)
  intro θ₁ cp cs cr
  obtain ⟨n₀,cut⟩ := paper_cutoffs z a ρ θ₁ (4*share j) γ₀ N zp tiny width narrow
    hn g gp₀ cp cs cr
  obtain ⟨n₁,small⟩ := route_threshold N
    (by positivity : 0 < min ε (min (γ₀ / (4*b)) δ))
  obtain ⟨n₂,ex⟩ := Stage.single_threshold N g ep kp
  refine ⟨max (max n₀ n₁) n₂,?_⟩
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
  refine ⟨c,lam,rho,theta,cost,hn,?_⟩
  intro α pos
  obtain ⟨J,jmin,β,bpos,bs,M,K,go⟩ :=
    path_host pn hn α pos c z a γ₀ (weightThreshold z) (protectionRate N)
      ng zp (by linarith only [narrow,width,zp]) tiny lam.le (by rw [rho]; exact width)
      cost hl cube sq j p hj hp pp ps (by rw [theta]; exact cp) area.le
      upper thin budget ε ep room sm L b t₀ (by linarith only [lp]) bp tp gp₀ window enough fit bd size
      δ τ cap ξ H dp dl tau capP xp xs base mass occ core tail
  have hp' : 0 < Stage.routingTime (4*share j) b t₀ γ₀ β := by
    unfold Stage.routingTime Walk.duration
    omega
  obtain ⟨K₂,ready⟩ := targets.affordable g ep
    (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    (Walk.flowLength_pos g lp' hp')
  obtain ⟨K₃,big⟩ := exists_nat_ge (4/z^2)
  refine ⟨J,jmin,β,bpos,bs,M,max (max (max K K') K₂) K₃,?_⟩
  intro D hd'
  obtain ⟨pre,hk₃⟩ := max_le_iff.mp hd'
  refine ⟨(div_le_iff₀' (by positivity : 0 < z^2)).mp (big.trans (Nat.cast_le.mpr hk₃)),?_⟩
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp pre
  obtain ⟨hd,hk⟩ := max_le_iff.mp hk₁
  obtain ⟨k,r,fit,least,lt,split,rd,half,host⟩ := go D hd
  refine ⟨k,r,fit,least,lt,split,?_,rd,half,extra D hk,?_⟩
  · have eq : (r:ℝ) + ((2^k:ℕ):ℝ) = D + 2 := by exact_mod_cast split
    linarith only [lt,eq,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg (α := ℝ) D)]
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  have th := ph.transfers cost (by omega) row hl zp.le cube (ready D hk₂ r rd half) (extra D hk)
  exact ⟨X,hc,th.local_tests cost (by omega) rd⟩

end
end MultiTotal.Graph
