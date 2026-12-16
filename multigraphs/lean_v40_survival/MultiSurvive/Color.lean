import MultiSurvive.Rounds
import MultiRecolor.Realize
import MultiSelected.Host
import MultiRecolor.Host
import MultiSelected.Theorem
import MultiLate.Remaining
import MultiLate.Host
import MultiRecolor.Theorem

/-! Theorem 5.5 and the residual graph with their initial split. -/

/-! The interchanges on the same host as the joint path and transfer estimates. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

def TrackedPaintedTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ δ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D ∧
      ∃ s : D.Screen,
        s.near = First.Contacts.near G.underlying d scale O W (original G P N d) ∧
        Walk.Transfers (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (First.Contacts.light G.underlying d scale O W (original G P N d))
          (flowLength (4*share j) L h) s ∧
        Walk.Recolored (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (flowLength (4*share j) L h) s G.underlying O W (original G P N d)
          (testPart G P N d) scale δ ((σ^2)^2) ∧
        Holder.PaperBounds D G.underlying (original G P N d) O W σ scale ν ∧
        Holder.TrialBounds D G.underlying (original G P N d) O W σ scale ν ∧
        let sites := roots G.underlying (original G P N d) (visitFamily G P Q) s.near
          (First.Contacts.light G.underlying d scale O W (original G P N d))
        let paths := positivePath D
        Incidence sites (rootBound N d) ∧ Incidence paths (pathBound m N d) ∧
        ∀ n : ℕ, Incidence (checks sites paths r n)
          (checkBound r n (rootBound N d) (pathBound m N d)) ∧
          Incidence (Holder.join (checks sites paths r n) (flip (checks sites paths r n)))
            (checkBound r n (rootBound N d) (pathBound m N d) ^ 2)

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ δ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 4400000 in
theorem TrackedSelectedTransfers.recolor
    (q : TrackedSelectedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W) :
    TrackedPaintedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,picked,paper,trials,tests⟩ := q
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,?_,paper,trials,tests⟩
  obtain ⟨link,_⟩ := trials
  have p := c.final
  unfold Prepared at p
  exact picked.recolor spec p.zones link.incl
    (link.contacts.light_bounds (original G P N d) S (by have := link.big; omega) link.ht).1

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def TrackedPaintedHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedPaintedTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem TrackedSelectedHost.recolor (ph : X.TrackedSelectedHost c j r h m t η ε L z cap τ κ ν δ) :
    X.TrackedPaintedHost c j r h m t η ε L z cap τ κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.recolor⟩

end
end MultiTotal.Graph.Extraction

/-! Theorem 5.5 from a regular multigraph of
multiplicity at most two. The total discrepancy tolerance and the
transfer tolerance can be chosen after the dyadic reserve fraction. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_5_with_split (p : ℕ) (hp : 1 ≤ p)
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
                X.TrackedPaintedHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L z' cap τ κ ν δ := by
  obtain ⟨z,j,zp,smallZ,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,b₀,bp,go₁⟩ :=
    exact_trials_with_split p hp a ρ ν (min c₀ (ν/800)) (by positivity) tiny rp narrow vp vl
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

/-! All bounds on the remaining graph come from the same
named early coloring, with the original protected names and reserve. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

open TotalColoring.Oriented

def TrackedLateInput (pieces : I → Prop) (p j r h m : ℕ) (θ η t ε L κ ν scale σ δ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (T Z : Fin r → Finset (↥((H).inside (X)))) (paths : System.Trial (↥(X)) (Fin r) m → Prop)
      (paint : ↥(X) → Option (Fin r)),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      Walk.Painted (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
        U₁ T Z S A B k G.underlying O W (original G P N d) (testPart G P N d)
        d scale δ ((σ^2)^2) ν paths paint ∧
      Walk.SiteCounts (H₀) U₁ Z (testPart G P N d) m d ∧
      Remaining G P Q A B S R F Z paint p η κ δ

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ δ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

variable {p : ℕ}

set_option maxHeartbeats 6200000 in
theorem TrackedPaintedTransfers.late
    (q : TrackedPaintedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W)
    (host : ∀ v, (H).deg v = d)
    (sc : LateScale d N m (4*share j) η t)
    (pal : 3*(d:ℝ)/4 ≤ r) (split : p+r = d+2) (room : (p:ℝ) ≤ 2*(4*share j)*d) :
    TrackedLateInput G P Q pieces p j r h m θ η t ε L κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,out,paper,trials,tests⟩ := q
  obtain ⟨tab,x,T,law,pos,safe,swaps,sets,sites,dis,ind,prior,avg,
    M,paths,usedEq,ins,pack,counts,terminal,Z,paint,done,misses⟩ := out
  have changes := done.site_counts swaps sets sites (testPart_watched G P Q)
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,U,T,Z,paths,paint,ok,done,changes,?_⟩
  have cost := ok.reserves c sc changes done.matchings done.separate
  refine ⟨(ok.contact_bounds c.setting.bounds changes done.matchings).early sc c.setting.geom pal,
    swaps.after done.individual done.total (ok.before c.setting),done.protected_uncolored,?_,
    ?_,cost.1,cost.2⟩
  · intro v hv
    simpa only [Fintype.card_fin] using done.live_degree_sum v hv (c.setting.live_degree host v hv)
  · intro i hi x hx
    exact ok.pair_degree c c.paired_split host rfl changes done.matchings done.separate
      sc.pair split room hi hx

end
end MultiTotal.Stage

/-! A single graph-level entry point to the uncolored graph estimates.
The final degree bound is increased after the walk length is fixed. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def TrackedLateHost (c : Cutoffs N n) (p j r h m : ℕ) (t η ε L κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedLateInput G P B (X.smallPart c) p j r h m c.θ η t ε L κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem TrackedPaintedHost.late (ph : X.TrackedPaintedHost c j r h m t η ε L z cap τ κ ν δ)
    (sc : Stage.LateScale D N m (4*TotalColoring.Reserve.share j) η t)
    (pal : 3*(D:ℝ)/4 ≤ r) (split : p+r=D+2) (room : (p:ℝ) ≤ 2*(4*TotalColoring.Reserve.share j)*D) :
    X.TrackedLateHost c p j r h m t η ε L κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.late host sc pal split room⟩

end
end MultiTotal.Graph.Extraction

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem after_early_with_split (p : ℕ) (hp : 1 ≤ p)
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
                X.TrackedLateHost c (2^k) j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L κ ν δ := by
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    theorem_5_5_with_split p hp a ρ ν c₀ small tiny rp narrow vp vl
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
