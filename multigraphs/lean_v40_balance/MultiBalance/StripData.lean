import MultiMain.TallyEquation
import MultiTotal.Balance

/-! Delete the auxiliary vertices of the paired padding blocks by
removing every selected name incident to one of them. The full vertex
type is retained for subsequent changes of colors. The live vertices
are the ones on which misses are to be distributed. -/

namespace MultiTotal.Stage

open Finset Graph Protect TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d r : ℕ}

def live (N d : ℕ) : Finset (G.PadVertex P N d) := univ.filter (visible G P)

theorem mem_live {v : G.PadVertex P N d} :
    v ∈ live G P N d ↔ ∀ i, v ∈ padSet (G.padEmbed P N d) i → P.opposite i = i := by
  simp only [live,mem_filter,mem_univ,true_and,visible,block_pad]

theorem live_side (N d : ℕ) {i : I} (hi : P.opposite i = i) (b : Bool) :
    padSide (G.padEmbed P N d) (i,b) ⊆ live G P N d := by
  intro v hv
  have hit := (block_pad G P v i).mp (padSide_sub _ (i,b) hv)
  refine (mem_live G P).mpr ?_
  intro j hj
  have eq := Option.some.inj (hit.symm.trans ((block_pad G P v j).mp hj))
  exact eq ▸ hi

theorem live_neighbors (Q : G.PadGraphs P N d) (y) :
    regionNeighbors G P Q y ⊆ live G P N d :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

def keepVertex (x : G.PadVertex P N d) := x ∈ live G P N d ∨ x.isLeft

variable (Q : G.PadGraphs P N d) (C : Finset (G.padHost P Q).EdgeType)
    (J : SimpleGraph (G.PadVertex P N d)) (U : Fin r → Finset (↥C ⊕ J.edgeSet))

local notation "B" => onHost G P Q C J

def strip : Finset (↥C ⊕ J.edgeSet) :=
  (univ.biUnion U).filter fun e => keepVertex G P ((B).a e) ∧ keepVertex G P ((B).b e)

abbrev stripped := (B).spanning (strip G P Q C J U)

theorem mem_strip {e : ↥C ⊕ J.edgeSet} :
    e ∈ strip G P Q C J U ↔ (∃ i, e ∈ U i) ∧
      keepVertex G P ((B).a e) ∧ keepVertex G P ((B).b e) := by
  simp [strip]

end
end MultiTotal.Stage
