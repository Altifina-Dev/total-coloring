import MultiRestriction.Counts
import MultiRestriction.Virtual
import MultiSwitch.SlotFrame

/-! A choice of the same original copy for every matching. A single
set W accounts for all additional losses, even for overlapping tests. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ}
    [Fintype E] {W : Finset V}
    {U : Finset ((Bool × E) ⊕ V)} {idx : V → Option (Fin p)}
    {ix : Bool × V → Option (Fin p)}

set_option maxHeartbeats 1300000 in
theorem trace (sep : ∀ i j : Bool × I, Disjoint ((L i.2).map (put i.1)) ((Z j.2).map (put j.1)))
    [DecidableEq ((Unit × ((Bool × E) ⊕ V)) ⊕ ↥(slotNet G L Z sep).edgeSet)]
    (sub : U ⊆ active Bool univ W)
    (h :
      let J' := graph G (Entry.pair V)
      let T' := enlarge T (Entry.pair V) idx
      let L' := fun ki : Bool × I => (L ki.2).map (put ki.1)
      let Z' := fun ki : Bool × I => (Z ki.2).map (put ki.1)
      let B := Switch.initial J' univ L' Z' sep
      let T'' := Switch.slotFrame T' (Graph.simpleNames B) ix
      let L'' := fun ki : Unit × Bool × I => (L' ki.2).map (put ki.1)
      let Z'' := fun ki : Unit × Bool × I => (Z' ki.2).map (put ki.1)
      ∃ (R : Fin t → _), ∃ D, Result T'' L'' Z'' (fun ki => w ki.2.2)
        (repeatTests Unit (repeatTests Bool H)) (copies Unit (↥B.edgeSet) U)
        (vertical _ univ) N s b η δ R D) (k : Bool) :
    ∃ (M : Fin t → _), ∃ D F u, Trace T L Z w H (edgeSlice U k) W N s b η δ M D F u := by
  obtain ⟨R,D,res⟩ := h
  obtain ⟨F,keep,fresh,separate⟩ := slot_pairs G L Z sep (fun c => (R c).toRight)
    (right_dis res.pack.disjoint) k
  have base := Tests.restrict (K := Unit) (T := enlarge T (Entry.pair V) idx)
    (J' := Graph.simpleNames (slotNet G L Z sep)) (real := fun _ => True) (lab := artLab ix)
    (virt := univ) (L := fun ki : Bool × I => (L ki.2).map (put ki.1))
    (Z := fun ki : Bool × I => (Z ki.2).map (put ki.1))
    (w := fun ki => w ki.2) (H := repeatTests Bool H) (results res) ()
  have num := Tests.restrict (K := Bool) (T := T) (L := L) (Z := Z) (w := w)
    (H := H) (J' := Entry.pair V) (real := fun _ => False) (lab := artLab idx)
    (virt := ∅) base k
  refine ⟨old R k,privatePairs D k,F,_,⟨?_,?_,count_degrees (T := T) (idx := idx) res.pack k keep,
    private_valid (T := T) (idx := idx) res.pack k,fresh,separate⟩,?_,num,change (T := T) (idx := idx) res.pack k keep sub⟩
  · intro c e he
    exact (mem_edgeSlice U k e).mpr (outer_subset (T := T) (idx := idx) res.pack c ((mem_edgeSlice _ k e).mp he))
  · exact slice_dis (slice_dis res.pack.disjoint ()) k
  · intro x
    have slots := res.slots ((),k,x)
    rw [used_vertical] at slots
    simp only [added,keep]
    exact slots

end
end MultiTotal.Restriction
