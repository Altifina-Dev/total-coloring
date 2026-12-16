import MultiDivision.Divide
import MultiDivision.Labels

/-! An actual edge and vertex coloring of the exterior and boundary.
The two disjoint kinds of colors use one palette of size r + p.
The early matchings retain their original name sets. -/

namespace MultiTotal.Bits

open Finset Graph Attach
open scoped Classical
noncomputable section

theorem Divided.labels {V E I C : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq C]
    {G : Graph V E} {W : I → Finset V} {p d : ℕ} {u θ ν : ℝ} {H : SimpleGraph V}
    [DecidableRel H.Adj] {O : Finset V} {L : Finset (Finset V)} {paint : V → Option C}
    (h : Divided G W p u H d θ ν O L paint) :
    ∃ (M : G.Painting (Fin p)) (f : ↥O → C ⊕ Fin p),
      Extended H d θ ν O L paint (Function.Embedding.refl V) M f := by
  obtain ⟨B,T,fin,inst,loc,sep,K,_,_,_,choose⟩ := h
  let F : PairedParts (V ⊕ Σ i, B i) :=
    ⟨∅,by simp,id,by simp,by simp⟩
  have out : ∀ x ∈ O, ∀ U ∈ F.blocks, Sum.inl x ∉ U := by simp [F,PairedParts.blocks]
  obtain ⟨A,f,_,_,_,ext⟩ := choose F out
  exact ⟨expand A,f,ext⟩

end
end MultiTotal.Bits

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk Bits
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r h j k p m : ℕ} (Q : G.PadGraphs P N d)
    [DecidableRel G.underlying.Adj]

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def BoundaryLabels (p r : ℕ) (scale ν : ℝ) (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (Z : Fin r → Finset (H₀).EdgeType) (paint : ↥(X) → Option (Fin r))
    (M : (G.spanning (translate G P Q (uncolored Z))).Painting (Fin p))
    (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)) (f : ↥O → Fin r ⊕ Fin p),
    Joined G (G.keptEdges P) (translate G P Q (uncolored Z))
      (fun i => translate G P Q (Z i)) G.underlying d scale ν O W (paint ∘ original G P N d) M A f ∧
    ∀ x ∈ O, ∀ i, paint (original G P N d x) = some i ↔
      ¬((H₀).star (Z i) (original G P N d x)).Nonempty

variable {G P Q} {pieces : I → Prop} {θ η t ε L κ ν scale σ δ β : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 2600000 in
theorem Split.boundary
    (input : Split G P Q pieces p j r h m θ η t ε L κ ν scale σ δ β O W)
    (out : ∀ x ∈ O, P.exterior x) : BoundaryLabels G P Q p r scale ν O W := by
  obtain ⟨K,inst,A,B,S,R,R',F,k,_,_,U,T,Z,paths,paint,_,done,_,_,_,div⟩ := input
  obtain ⟨J,inst',D,_,_,h⟩ := div
  obtain ⟨M,f,ext⟩ := h.labels
  obtain ⟨A',joined⟩ := join_labels G P Q done.matchings done.separate out
    (fun x hx c => (done.label _ (done.live x hx) c).mp) ext
  exact ⟨Z,paint,M,A',f,joined,fun x hx => done.label _ (done.live x hx)⟩

end
end MultiTotal.Stage
