import TotalColoring.SplitComponents

/-! Section 3. Forget the directions in a subset of the oriented edges.
Uniqueness of the original direction preserves edge counts and separates
the two complementary subgraphs. -/

namespace TotalColoring.Split

open Finset SimpleGraph

variable {V I : Type} [DecidableEq V]

def graphOf (G : SimpleGraph V) (U : Finset (V × V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x, y) ∈ U ∨ (y, x) ∈ U)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

instance graphOfDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset (V × V)) :
    DecidableRel (graphOf G U).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ ((x, y) ∈ U ∨ (y, x) ∈ U)))

omit [DecidableEq V] in
theorem graphOf_le (G : SimpleGraph V) (U : Finset (V × V)) : graphOf G U ≤ G :=
  fun _ _ h => h.1

namespace Orients

variable {G : SimpleGraph V} {A U : Finset (V × V)} (h : Orients G A) (sub : U ⊆ A)
include h sub

theorem graphOf_adj (x y : V) :
    (graphOf G U).Adj x y ↔ (x, y) ∈ U ∨ (y, x) ∈ U :=
  ⟨fun a => a.2, fun a => ⟨(h.edges x y).mpr (a.imp (fun t => sub t) (fun t => sub t)), a⟩⟩

theorem graphOf_union : G = graphOf G U ⊔ graphOf G (A \ U) := by
  refine le_antisymm ?_ (sup_le (graphOf_le G _) (graphOf_le G _))
  intro x y he
  rw [sup_adj, h.graphOf_adj sub, h.graphOf_adj sdiff_subset]
  rcases (h.edges x y).mp he with a | b
  · by_cases c : (x, y) ∈ U
    · exact .inl (.inl c)
    · exact .inr (.inl (mem_sdiff.mpr ⟨a, c⟩))
  · by_cases c : (y, x) ∈ U
    · exact .inl (.inr c)
    · exact .inr (.inr (mem_sdiff.mpr ⟨b, c⟩))

theorem graphOf_disjoint : Disjoint (graphOf G U) (graphOf G (A \ U)) := by
  apply SimpleGraph.disjoint_left.mpr
  intro x y e f
  rcases e.2 with a | a <;> rcases f.2 with b | b
  · exact (mem_sdiff.mp b).2 a
  · exact h.unique (sub a) (mem_sdiff.mp b).1
  · exact h.unique (sub a) (mem_sdiff.mp b).1
  · exact (mem_sdiff.mp b).2 a

variable [DecidableRel G.Adj]

theorem graphOf_internal (S : Finset V) :
    ((graphOf G U).induce (S : Set V)).edgeFinset.card = (internal U S).card := by
  let edge (p : V × V) (hp : p ∈ internal U S) : Sym2 ↥(S : Set V) :=
    s(⟨p.1, (mem_filter.mp hp).2.1⟩, ⟨p.2, (mem_filter.mp hp).2.2⟩)
  symm
  apply card_bij edge
  · intro p hp
    rw [mem_edgeFinset]
    exact (h.graphOf_adj sub p.1 p.2).mpr (.inl (mem_filter.mp hp).1)
  · intro p hp q hq eq
    unfold edge at eq
    rcases Sym2.eq_iff.mp eq with ⟨a, b⟩ | ⟨a, b⟩
    · exact Prod.ext (congrArg Subtype.val a) (congrArg Subtype.val b)
    · have swap : q = (p.2, p.1) :=
        Prod.ext (congrArg Subtype.val b.symm) (congrArg Subtype.val a.symm)
      have rev := sub (mem_filter.mp hq).1
      rw [swap] at rev
      exact (h.unique (sub (mem_filter.mp hp).1) rev).elim
  · intro e he
    obtain ⟨x, y⟩ := e
    have adj : (graphOf G U).Adj x.val y.val := mem_edgeFinset.mp he
    rcases (h.graphOf_adj sub _ _).mp adj with a | b
    · exact ⟨(x.val, y.val), mem_filter.mpr ⟨a, x.property, y.property⟩, rfl⟩
    · exact ⟨(y.val, x.val), mem_filter.mpr ⟨b, y.property, x.property⟩, Sym2.eq_swap⟩

variable [Fintype V]

theorem graphOf_degree (x : V) :
    (graphOf G U).degree x = (outgoing U x).card + (incoming U x).card :=
  (degrees_of_edges (h.graphOf_adj sub) (fun e f => h.unique (sub e) (sub f)) x).symm

theorem graphOf_class [DecidableEq I] (lab : V → V → I) (x : V) (i : I) :
    (((graphOf G U).neighborFinset x).filter fun y => lab x y = i).card =
      ((outgoing U x).filter fun e => lab x e.2 = i).card +
      ((incoming U x).filter fun e => lab x e.1 = i).card := by
  have eq : (graphOf G U).neighborFinset x =
      (outgoing U x).image Prod.snd ∪ (incoming U x).image Prod.fst := by
    ext y
    rw [mem_neighborFinset, h.graphOf_adj sub, mem_union, mem_outgoing_image, mem_incoming_image]
  have sep : Disjoint ((outgoing U x).image Prod.snd) ((incoming U x).image Prod.fst) :=
    Finset.disjoint_left.mpr fun y hy hz => h.unique
      (sub ((mem_outgoing_image x y).mp hy)) (sub ((mem_incoming_image x y).mp hz))
  rw [eq, filter_union, card_union_of_disjoint
    (sep.mono (filter_subset _ _) (filter_subset _ _)), filter_image, filter_image]
  congr 1
  · apply card_image_iff.mpr
    intro y hy z hz e
    simp only [mem_coe, mem_filter, outgoing] at hy hz
    exact Prod.ext (hy.1.2.trans hz.1.2.symm) e
  · apply card_image_iff.mpr
    intro y hy z hz e
    simp only [mem_coe, mem_filter, incoming] at hy hz
    exact Prod.ext e (hy.1.2.trans hz.1.2.symm)

end Orients
end TotalColoring.Split
