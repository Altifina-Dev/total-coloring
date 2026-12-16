import MultiSelected.Paper
import MultiHolder.Host
import MultiHolder.VacancyHost
import MultiTransfer.Local

/-! Both schedules and Theorem 5.4 use the same
host, palette, recoloring, transfers, screen and indexed paths. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

def RoundTransfers (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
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
theorem LocalTransfers.rounds (p : LocalTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale O W)
    (contacts : First.Contacts G.underlying d σ O W) (away : ∀ x ∈ O, P.exterior x)
    (price : Holder.PaperPrices d σ scale ν cap)
    (pal : (1-Graph.gain σ/4)*d ≤ r) (rd : r ≤ d) (htau : 0 ≤ τ) (row : τ+5*cap ≤ 1/2) :
    RoundTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale σ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,eq,transfers,tests⟩ := p
  let link := c.multilink ok spec contacts away price.size price.base.ht price.base.wp.le
    price.base.tiny price.base.beta price.base.small row
  refine ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,eq,transfers,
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

def RoundHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RoundTransfers G P B j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem LocalHost.rounds (ph : X.LocalHost c j r h m t η ε L z cap τ κ ν)
    (rate : 3 * Selection.rate N n ≤ 100 * σ)
    (price : Holder.PaperPrices D σ (weightThreshold σ) ν cap)
    (pal : (1-gain σ/4)*D ≤ r) (rd : r ≤ D) (htau : 0 ≤ τ) (row : τ+5*cap ≤ 1/2) :
    X.RoundHost c j r h m t η ε L z cap τ κ ν := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  obtain ⟨contacts,away⟩ := X.exterior_contacts c rate
  exact ⟨B,pads,host,mult,gap,law,path.rounds contacts away price pal rd htau row⟩

end
end MultiTotal.Graph.Extraction
