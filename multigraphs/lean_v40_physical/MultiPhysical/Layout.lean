import MultiPhysical.Start
import MultiPhysical.Paired

/-! The boundary of an ungrouped part counts just the original
names. At grouped parts, all surviving incidences are original.
The unused right side of an ordinary grouped part is empty. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} (C : Grouping P J)

abbrev Index := (J × Bool) ⊕ ↥C.K

def part : Index C → Finset V :=
  Sum.elim (fun i => if i.2 then C.L i.1 else C.R i.1) (fun i => P.part i.val)

theorem part_index (i : I) : ∃ k, part C k = P.part i := by
  by_cases mem : i ∈ C.K
  · exact ⟨.inr ⟨i,mem⟩,rfl⟩
  obtain ⟨j,hj⟩ := C.cover i mem
  rcases hj with rfl | rfl
  · exact ⟨.inl (j,true),rfl⟩
  by_cases fixed : P.opposite (C.head j) = C.head j
  · rw [fixed]
    exact ⟨.inl (j,true),rfl⟩
  exact ⟨.inl (j,false),ite_eq_right fixed⟩

variable [DecidableEq V]

private theorem sub {x : V} {i : J} {w : Bool} (h : x ∈ part C (.inl (i,w))) :
    x ∈ C.body i := by
  cases w
  · exact mem_union_right _ h
  · exact mem_union_left _ h

private theorem apart {x : V} {i : J} {w : Bool} {j : ↥C.K}
    (h : x ∈ part C (.inl (i,w))) (h' : x ∈ part C (.inr j)) : False := by
  obtain ⟨k,off,mem⟩ := C.index (sub C h)
  exact off ((P.unique mem (show x ∈ P.part j.val from h')).symm ▸ j.property)

theorem part_disjoint : Pairwise fun i j => Disjoint (part C i) (part C j) := by
  rintro (⟨i,w⟩|i) (⟨j,z⟩|j) ne <;> refine disjoint_left.mpr ?_ <;> intro x hi hj
  · have eq := C.unique (sub C hi) (sub C hj)
    subst j
    cases w <;> cases z
    · exact ne rfl
    · exact disjoint_left.mp (C.disjoint i) hj hi
    · exact disjoint_left.mp (C.disjoint i) hi hj
    · exact ne rfl
  · exact apart C hi hj
  · exact apart C hj hi
  · exact ne (congrArg Sum.inr (Subtype.ext (P.unique hi hj)))

variable {C} [Fintype V] [Fintype E] {μ d N : ℕ} {θ : ℝ} (B : Packing C G μ d θ)
    (Q : G.PadGraphs C.pads N d)

def layout : Shortcut.Layout ↥(vertices C G N d)
    (Edge (activeGraph C G Q) (vertices C G N d) E) (Core C) (Index C) where
  grouped := Sum.isLeft
  kind := Sum.elim (fun i => .grouped (B.shore (C.Aux G N d) i.1 i.2).card)
    (fun i => if C.pads.opposite i = i then .ordinary else .paired)
  part i := (part C i).map (orig C G N d)
  boundary := Sum.elim (fun _ => reserved C G Q univ) (fun _ => reserved C G Q (base C G Q))
  beta := Sum.elim (fun _ => 0) (Inputs.weight C G d)

theorem layout_disjoint : Pairwise fun i j => Disjoint ((layout B Q).part i) ((layout B Q).part j) :=
  fun _ _ ne => (disjoint_map _).mpr (part_disjoint C ne)

end
end MultiTotal.Physical
