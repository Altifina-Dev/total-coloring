import MultiTransfer.Affordable
import MultiTransfer.Contact
import MultiTransfer.Host
import MultiTransfer.VisitsStarts
import MultiTransfer.Exterior
import MultiPath.Paper

/-! All three numbered conclusions of Theorem 5.4 on one and the
same system of paths. The matching switches use actual edge names. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

def PathTransfers (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale : ℝ)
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
          (flowLength (4*share j) L h) s

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 4200000 in
theorem Paths.transfers (p : Paths G P Q j r h m θ η t ε L z cap τ)
    (contacts : First.Contacts G.underlying d σ O W) (away : ∀ x ∈ O, P.exterior x)
    (host : ∀ x, (H).deg x = d) (np : 0 < N)
    (row : τ+5*cap ≤ 1/2) (ht : 0 < scale) (pos : 0 ≤ σ) (tiny : 100*σ ≤ scale^3/100)
    (ready : Affordable d r (flowLength (4*share j) L h) N (4*share j) ε τ
      (2048*10^8/L) κ ν scale (100*σ))
    (bounds : ∀ u : ℝ, (4*share j)*d/5 ≤ u →
      12*η*d + 2*(Real.log d)^2 ≤ ε*u/2 ∧
      9 * (4 * η * d / ε) + allowance d ≤ κ*d/10) :
    PathTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec⟩ := p.theorem_5_4_one
  have incl (x : V) (hx : x ∈ O) : original G P N d x ∈ S :=
    original_exterior G P N d c.setting.live_eq x (away x hx)
  let s := contacts.screen (original G P N d) D incl ready.1 row ht pos tiny
  refine ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,rfl,?_⟩
  obtain ⟨room,group⟩ := bounds k c.setting.scale.lower
  obtain ⟨inc,size,starts⟩ := ok.visits c.setting.live_eq host c.setting.pads np
  obtain ⟨nn,mass,rows,small⟩ :=
    contacts.light_bounds (original G P N d) S (by have := ready.1; omega) ht
  obtain ⟨m',a,q,cost⟩ := ready.2 k c.setting.scale.lower
    (Walk.misses (H₀) (fun i => narrow (H) (X) (U i)) S) S (visitFamily G P Q)
    (First.Contacts.light G.underlying d scale O W (original G P N d))
    ⟨inc,size,starts,nn,mass,rows,small⟩
  exact c.transfers room group ok inputs s cost

end
end MultiTotal.Stage
