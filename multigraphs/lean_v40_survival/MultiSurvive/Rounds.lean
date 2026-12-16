import MultiSurvive.Transfers
import MultiSelected.Paper
import MultiHolder.Host
import MultiHolder.VacancyHost
import MultiTransfer.Local
import MultiSelected.Rounds
import MultiTransfer.Theorem
import MultiSelected.Select
import MultiSelected.Parts

/-! Retain the split when selecting the trials. -/

/-! Both schedules and Theorem 5.4 use the same
host, palette, recoloring, transfers, screen and indexed paths. -/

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

def TrackedRoundTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ : ℝ)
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

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 3200000 in
theorem TrackedLocalTransfers.rounds (p : TrackedLocalTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W)
    (contacts : First.Contacts G.underlying d σ O W) (away : ∀ x ∈ O, P.exterior x)
    (price : Holder.PaperPrices d σ scale ν cap)
    (pal : (1-Graph.gain σ/4)*d ≤ r) (rd : r ≤ d) (htau : 0 ≤ τ) (row : τ+5*cap ≤ 1/2) :
    TrackedRoundTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,tests⟩ := p
  let link := c.multilink ok spec contacts away price.size price.base.ht price.base.wp.le
    price.base.tiny price.base.beta price.base.small row
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,
    price.trials link pal rd ?_,price.toPrices.trials link pal rd ?_,tests⟩
  · intro T steps last
    exact c.vacancy ok spec link T steps htau last
  · intro T steps last
    exact c.vacancy ok spec link T steps htau last

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def TrackedRoundHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedRoundTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem TrackedLocalHost.rounds (ph : X.TrackedLocalHost c j r h m t η ε L z cap τ κ ν)
    (rate : 3 * Selection.rate N n ≤ 100 * σ)
    (price : Holder.PaperPrices D σ (weightThreshold σ) ν cap)
    (pal : (1-gain σ/4)*D ≤ r) (rd : r ≤ D) (htau : 0 ≤ τ) (row : τ+5*cap ≤ 1/2) :
    X.TrackedRoundHost c j r h m t η ε L z cap τ κ ν := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  obtain ⟨contacts,away⟩ := X.exterior_contacts c rate
  exact ⟨B,pads,host,mult,gap,law,path.rounds contacts away price pal rd htau row⟩

end
end MultiTotal.Graph.Extraction

/-! Claim 10.2 and Claim 10.3 starting from a regular multigraph of
multiplicity at most two, including the minimum round count. The upper bound on the entry constant is
chosen before the walk length and before the input degree. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem exact_trials_with_split (p : ℕ) (hp : 1 ≤ p)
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
                X.TrackedRoundHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L δ cap τ κ ν := by
  obtain ⟨c₁,cp,base⟩ := TotalColoring.Flow.tail_small vp vl
  obtain ⟨z,j,zp,smallZ,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,go₁⟩ :=
    theorem_5_4_with_split p hp a ρ ν (min c₀ c₁) (by positivity) tiny rp narrow vp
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

/-! A simultaneous selection for the original exterior, all original
parts and all paired cores of a single padded host. -/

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

def TrackedSelectedTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ δ : ℝ)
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
        Walk.Picked (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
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
theorem TrackedRoundTransfers.choose (q : TrackedRoundTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ O W)
    (host : ∀ v, (H).deg v = d) (np : 1 ≤ N) (rd : r ≤ d)
    (small : 4*η ≤ 0.49*z) (mean : 2*(100*σ) ≤ ν/4)
    (price : Walk.Price N d m (Holder.duration σ) (4*share j) scale z ν δ τ cap
      ((σ^2)^2) (Graph.gain σ)) :
    TrackedSelectedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,paper,trials,tests⟩ := q
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,?_,paper,trials,tests⟩
  obtain ⟨link,T,table,ep,gp,steps,last,_,tail,_⟩ := trials
  have p := c.final
  unfold Prepared at p
  rw [← ep]
  refine spec.select p small (testPart G P N d) link T ?_ np (by rwa [Fintype.card_fin])
    (testPart_size G P Q host c.setting.pads np) (testPart_disjoint G P)
    (c.absent_bound ok spec) steps (by rwa [Fintype.card_fin]) mean tail inputs
    (avoid_tests G P Q c.setting.sides) eq transfers
  rw [ep,gp]
  exact price

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def TrackedSelectedHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedSelectedTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem TrackedRoundHost.choose (ph : X.TrackedRoundHost c j r h m t η ε L z cap τ κ ν)
    (np : 1 ≤ N) (rd : r ≤ D) (small : 4*η ≤ 0.49*z) (mean : 2*(100*σ) ≤ ν/4)
    (price : Walk.Price N D m (Holder.duration σ) (4*TotalColoring.Reserve.share j)
      (weightThreshold σ) z ν δ τ cap ((σ^2)^2) (gain σ)) :
    X.TrackedSelectedHost c j r h m t η ε L z cap τ κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.choose host np rd small mean price⟩

end
end MultiTotal.Graph.Extraction
