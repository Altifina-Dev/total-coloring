import MultiGrouped.Built
import MultiGrouped.VirtualActual
import MultiGrouped.ExtractBounds
import MultiGrouped.ExtractPad

/-! Initial auxiliary multigraph of Proposition 14.3. All choices
refer to the same selection and the same original names. The output
also retains the port and virtual names, the two types of pad vertices
and the entire packing for later projection. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E} {N d : ℕ}

def ports (G : Graph V E) (P : Parts I V) [Fintype I] (Q : G.PadGraphs P N d) :
    Finset (G.padHost P Q).EdgeType :=
  univ.filter fun e => match e with
    | .inl (.inr _) => True
    | _ => False

namespace Extraction

variable [DecidableEq V] [DecidableRel G.underlying.Adj]
    {n m μ : ℕ} {α : ℕ → ℝ} {β γ r a θ η τ : ℝ} (X : G.Extraction d n N m α r a β γ)
    (L : X.later.Tests)

structure Host (μ j : ℕ) (g b θ η τ : ℝ) where
  packing : Packing (X.grouping L) G μ d θ
  Q : G.PadGraphs (X.grouping L).pads N d
  pads : ∀ i, PadSpec N d (G.padDemand (X.grouping L).pads N d i) (Q i)
  degree : ∀ x, (G.padHost (X.grouping L).pads Q).deg x = d
  mult : (G.padHost (X.grouping L).pads Q).mu ≤ μ
  built : Built packing ((X.grouping L).support G Q degree) X L
    (G.virt (X.grouping L).pads Q) (G.ports (X.grouping L).pads Q) j g b η τ

theorem grouped_host (c : Cutoffs N n) (j : ℕ) (g b : ℝ)
    (parts : X.later.FixedPartBounds c L a (fixedScale μ))
    (reg : ∀ x, G.deg x = d) (mp : 0 < μ) (hm : G.mu ≤ μ)
    (ready : Ready N d) (large : 100*μ ≤ d)
    (hr : 100*r ≤ 1) (ha : a ≤ 1/10000) (small : a ≤ 1/(100*μ:ℝ))
    (tiny : 2*c.θ ≤ 1/(100*μ:ℝ)) (tc : c.θ ≤ θ) (tp : 0 < θ)
    (scale : 3*rate N n ≤ η) (hp : 0 < τ) :
    Nonempty (X.Host L μ j g b θ η τ) := by
  let C := X.grouping L
  obtain ⟨B⟩ := C.packing G mp X.positive tp reg (X.group_point L c parts tc)
  obtain ⟨Q,pads,degree,mult⟩ := G.fixed_padHost C.pads ready reg
    (G.padBounds_subParts _ C.K C.opp (X.pad_bounds L c parts hr ha)) mp hm
  have padding := C.padding G Q pads mp large (X.pad_point L c parts small tiny)
  obtain ⟨built⟩ := build_layout B (C.support G Q degree) X L (G.virt C.pads Q)
    (G.ports C.pads Q) j g b hp mp reg mult padding (fun x => (X.group_exterior L x).mp)
    (fun i => ⟨_,X.group_body L i⟩) (X.group_size L c parts) (X.group_weight L scale)
  exact ⟨⟨B,Q,pads,degree,mult,built⟩⟩

end Extraction
end
end MultiTotal.Graph
