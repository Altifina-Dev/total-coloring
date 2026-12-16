import MultiGrouped.ActiveStar
import MultiGrouped.Pad
import MultiGrouped.Support

/-! Pad just the ungrouped parts. Removing the remaining retained
names leaves a support for every packing of the grouped cores. -/

namespace MultiTotal.Graph.Grouping

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq V] (C : Grouping P J) (G : Graph V E) {μ N d : ℕ}

abbrev pads := subParts P C.K C.opp

abbrev Aux (N d : ℕ) := G.PadEnd C.pads d ⊕ G.PadExtra C.pads N d

omit [Fintype V] in
theorem inactive {U : Type} {v : V ⊕ U} (off : ¬ C.inside v) :
    ∀ x : V, v = .inl x → ∀ i, i ∉ C.K → x ∉ P.part i := by
  intro x eq i hi hx
  obtain ⟨j,hj⟩ := C.small_index hx hi
  exact off ⟨j,x,hj,eq⟩

def support (Q : G.PadGraphs C.pads N d) (reg : ∀ v, (G.padHost C.pads Q).deg v = d) :
    Support C G (G.padHost C.pads Q) (G.activePad P C.K C.opp Q) d where
  name := G.activeOriginal P C.K C.opp Q
  left := G.activeOriginal_a P C.K C.opp Q
  right := G.activeOriginal_b P C.K C.opp Q
  degree v off := by
    rw [G.activePad_full P C.K C.opp Q v (C.inactive off)]
    exact reg v
  load j x hx := by
    obtain ⟨i,hi,xi⟩ := C.index hx
    exact G.activePad_card P C.K C.opp Q hi xi

theorem prepare (r : Ready N d) (reg : ∀ v, G.deg v = d)
    (bounds : G.PadBounds P N d) (mp : 0 < μ) (hm : G.mu ≤ μ) :
    ∃ Q : G.PadGraphs C.pads N d,
      (∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) ∧
      (G.padHost C.pads Q).mu ≤ μ ∧
      Nonempty (Support C G (G.padHost C.pads Q) (G.activePad P C.K C.opp Q) d) := by
  obtain ⟨Q,h,reg',mult⟩ := G.fixed_padHost C.pads r reg
    (G.padBounds_subParts P C.K C.opp bounds) mp hm
  exact ⟨Q,h,mult,⟨C.support G Q reg'⟩⟩

end
end MultiTotal.Graph.Grouping
