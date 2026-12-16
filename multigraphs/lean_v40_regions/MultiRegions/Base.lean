import MultiRows.Regular
import MultiShortcut.Transfer
import MultiGrouped.Virtual

/-! Ordinary padding and the two sets of restored names on
the expanded vertex set. Internal original names occupy the
second summand, disjoint from all names in the active host. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq V] (C : Grouping P J) (G : Graph V E) {N d : ℕ}

def ordinary (N d : ℕ) :=
  (live C G N d).filter fun x => x.val ∈ inner (G.padEmbed C.pads N d) univ

def cores (N d : ℕ) (i : Core C) := A C G N d i ∪ Physical.B C G N d i

variable (Q : G.PadGraphs C.pads N d)

def virtualNames :=
  reserved C G Q (univ.filter fun e => e.val ∈ G.virt C.pads Q)

def restored [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType] :=
  reserved C G Q univ ∪ (G.keptEdges P)ᶜ.map Function.Embedding.inr

theorem mem_ordinary (x : ↥(vertices C G N d)) :
    x ∈ ordinary C G N d ↔ x ∈ live C G N d ∧ x.val ∈ inner (G.padEmbed C.pads N d) univ :=
  mem_filter

theorem away (N d : ℕ) (i : Core C) :
    Disjoint (cores C G N d i) (ordinary C G N d) :=
  disjoint_left.mpr fun x hx hy => (zones C G N d).out x ((mem_ordinary C G x).mp hy).1 i hx

end
end MultiTotal.Regions
