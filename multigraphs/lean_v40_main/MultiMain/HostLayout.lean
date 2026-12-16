import MultiMain.Blocks
import MultiMain.RestoreLayout
import MultiStages.LiftNamesFirst

/-! Instantiate the block and target conditions at every receiving part.
The lifted protected names are all original, hence no deletion touches
the short side or consumes a virtual name. -/

namespace MultiTotal.Protect

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))

theorem host_layout (H : Finset V) (F : Finset E) :
    let ι := (Function.Embedding.inl : V ↪ G.PadVertex P N d)
    RestoreLayout (G.pruneLayout pads) (G.liftNames P Q F) (H.map ι)
      ((receivers P d).map ι) (fun i => (pieces P d i).map ι) := by
  refine ⟨?_,?_,?_,?_,?_,together G P N d⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    obtain ⟨i,_,_,hi⟩ := (receivers_iff P d v).mp hv
    exact G.original_long pads hi
  · apply disjoint_left.mpr
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    exact G.original_not_short pads v
  · apply disjoint_left.mpr
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    exact G.original_not_short pads v
  · intro x hx
    obtain ⟨_,i,z,rfl⟩ := mem_filter.mp hx
    exact G.liftNames_short P Q F i z
  · intro e he
    obtain ⟨z,_,rfl⟩ := (G.mem_liftNames P Q).mp he
    exact Bool.false_ne_true

end
end MultiTotal.Protect
