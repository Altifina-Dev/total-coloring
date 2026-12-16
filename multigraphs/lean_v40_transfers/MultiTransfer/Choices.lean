import MultiTransfer.Initial
import MultiPath.Choices
import MultiTransfer.Extracted

/-! Parameters through the three numbered conclusions of Theorem 5.4.
All thresholds for the switches are fixed before the graph. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem large_return (τ κ ν : ℝ) (tau : 0 < τ) (kp : 0 < κ) (vp : 0 < ν) :
    ∃ L : ℝ, 1 ≤ L ∧ 2048*10^8/L ≤ 1/100 ∧ 100*(2048*10^8/L) ≤ κ ∧
      200*(2048*10^8/L) ≤ τ ∧ 64*(2048*10^8/L) ≤ ν := by
  let b := min (min (1/100) (κ/100)) (min (τ/200) (ν/64))
  have bp : 0 < b := by unfold b; positivity
  let L := max 1 (2048*10^8/b)
  have lp : 1 ≤ L := le_max_left _ _
  have bound : 2048*10^8/L ≤ b :=
    (div_le_iff₀ (by linarith only [lp] : 0 < L)).mpr
      (by rw [mul_comm b L]; exact (div_le_iff₀ bp).mp (le_max_right _ _))
  obtain ⟨le,k,t,v⟩ := (show 2048*10^8/L ≤ 1/100 ∧ 2048*10^8/L ≤ κ/100 ∧
      2048*10^8/L ≤ τ/200 ∧ 2048*10^8/L ≤ ν/64 by
    simpa only [b,le_min_iff,and_assoc] using bound)
  exact ⟨L,lp,le,by linarith only [k],by linarith only [t],by linarith only [v]⟩

set_option maxHeartbeats 5000000 in
theorem transfer_choices (p : ℕ) (hp : 1 ≤ p)
    (δ τ cap : ℝ) (dp : 0 < δ) (dl : δ ≤ 1) (tau : 0 < τ) (capP : 0 < cap)
    (κ ν : ℝ) (kp : 0 < κ) (vp : 0 < ν) (row : τ+5*cap ≤ 1/2) :
    ∃ L : ℝ, 1 ≤ L ∧ 2048*10^8/L ≤ 1/100 ∧ 100*(2048*10^8/L) ≤ κ ∧
      200*(2048*10^8/L) ≤ τ ∧ 64*(2048*10^8/L) ≤ ν ∧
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
                X.TransferHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L δ cap τ κ ν := by
  obtain ⟨L,lp,tl,ts,av,light⟩ := large_return τ κ ν tau kp vp
  refine ⟨L,lp,tl,ts,av,light,?_⟩
  obtain ⟨z,a,ρ,zp,tiny,width,narrow,hl,cube,sq,baseV,tinyV⟩ := transfer_constants ν vp
  have lp' : 0 < L := by linarith only [lp]
  have targets : Walk.Targets τ (2048*10^8/L) κ ν (weightThreshold z) (100*z) := by
    refine ⟨tau,by positivity,tl,ts,kp,av,hl,baseV,tinyV,?_⟩
    have le : 100*z ≤ 1 := by linarith only [width,narrow,tiny]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) le)
      (by norm_num)).trans light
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
  have hp' : 0 < Stage.routingTime (4*share j) b t₀ γ₀ β := by
    unfold Stage.routingTime Walk.duration
    omega
  obtain ⟨K₂,ready⟩ := targets.affordable g ep
    (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    (Walk.flowLength_pos g lp' hp')
  refine ⟨J,jmin,β,bpos,bs,M,max (max K K') K₂,?_⟩
  intro D hd'
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hd'
  obtain ⟨hd,hk⟩ := max_le_iff.mp hk₁
  obtain ⟨k,r,fit,least,lt,split,rd,half,host⟩ := go D hd
  refine ⟨k,r,fit,least,lt,split,?_,rd,half,extra D hk,?_⟩
  · have eq : (r:ℝ) + ((2^k:ℕ):ℝ) = D + 2 := by exact_mod_cast split
    linarith only [lt,eq,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg (α := ℝ) D)]
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,ph.transfers cost (by omega) row hl zp.le cube (ready D hk₂ r rd half) (extra D hk)⟩

end
end MultiTotal.Graph
