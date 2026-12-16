import MultiSelected.Rounds
import MultiSelected.Select
import MultiSelected.Parts

/-! A simultaneous selection for the original exterior, all original
parts and all paired cores of a single padded host. -/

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

def SelectedTransfers (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ δ : ℝ)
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
theorem RoundTransfers.choose (q : RoundTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale σ O W)
    (host : ∀ v, (H).deg v = d) (np : 1 ≤ N) (rd : r ≤ d)
    (small : 4*η ≤ 0.49*z) (mean : 2*(100*σ) ≤ ν/4)
    (price : Walk.Price N d m (Holder.duration σ) (4*share j) scale z ν δ τ cap
      ((σ^2)^2) (Graph.gain σ)) :
    SelectedTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,eq,transfers,paper,trials,tests⟩ := q
  refine ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,eq,transfers,?_,paper,trials,tests⟩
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

def SelectedHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.SelectedTransfers G P B j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem RoundHost.choose (ph : X.RoundHost c j r h m t η ε L z cap τ κ ν)
    (np : 1 ≤ N) (rd : r ≤ D) (small : 4*η ≤ 0.49*z) (mean : 2*(100*σ) ≤ ν/4)
    (price : Walk.Price N D m (Holder.duration σ) (4*TotalColoring.Reserve.share j)
      (weightThreshold σ) z ν δ τ cap ((σ^2)^2) (gain σ)) :
    X.SelectedHost c j r h m t η ε L z cap τ κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.choose host np rd small mean price⟩

end
end MultiTotal.Graph.Extraction
