import MultiTransfer.Roots
import MultiTransfer.Reach
import MultiTransfer.Branches
import MultiTransfer.Extracted

/-! The path incidence and test bounds hold for the same recoloring
and the same system as the average in Theorem 5.4(3). -/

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

def LocalTransfers (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale : ℝ)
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
theorem PathTransfers.local_tests (p : PathTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale O W)
    (contacts : First.Contacts G.underlying d σ O W) (host : ∀ x, (H).deg x = d)
    (np : 0 < N) (rd : r ≤ d) (targets : G.PadBounds P N d → ∀ s ∈ W, s.card ≤ (N+2)*d) :
    LocalTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,eq,transfers⟩ := p
  refine ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,eq,transfers,?_⟩
  have sym (x y) (hy : x ∈ s.near y) : y ∈ s.near x := by
    rw [eq] at hy ⊢
    exact First.Contacts.near_symm _ _ _ _ _ _ hy
  have bd (x) : (s.near x).card ≤ d := by
    by_cases hx : x ∈ S
    · exact s.bound x hx
    have e : s.near x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hx (s.sub y (sym y x hy))
    rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨load,size,_⟩ := ok.visits c.setting.live_eq host c.setting.pads np
  have size' : ∀ Z ∈ visitFamily G P Q, Z.card ≤ 4002*N*d := by
    intro Z hZ
    exact_mod_cast size Z hZ
  have hroot := roots_incidence (θ := scale) (original G P N d) (visitFamily G P Q)
    contacts bd sym load size' (targets c.setting.bounds)
  have pdata := c.final
  unfold Prepared at pdata
  have hpath := path_incidence D (spec.row_support pdata) (by rwa [Fintype.card_fin])
  exact ⟨hroot,hpath,fun n => ⟨incidence_checks hroot hpath r n,overlap_checks hroot hpath r n⟩⟩

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def LocalHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.LocalTransfers G P B j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem TransferHost.local_tests (ph : X.TransferHost c j r h m t η ε L z cap τ κ ν)
    (rate : 3 * Selection.rate N n ≤ 100 * σ) (np : 0 < N) (rd : r ≤ D) :
    X.LocalHost c j r h m t η ε L z cap τ κ ν := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.local_tests (X.exterior_contacts c rate).1
    host np rd (X.target_size c)⟩

end
end MultiTotal.Graph.Extraction
