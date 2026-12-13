import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Section 3. An orientation lists one ordered pair for each edge.
The two disjoint sets of neighbors account for the original degree. -/

namespace TotalColoring.Split

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

def outgoing (E : Finset (V × V)) (x : V) := E.filter fun e => e.1 = x

def incoming (E : Finset (V × V)) (x : V) := E.filter fun e => e.2 = x

structure Orients (G : SimpleGraph V) (E : Finset (V × V)) : Prop where
  edges : ∀ x y, G.Adj x y ↔ (x, y) ∈ E ∨ (y, x) ∈ E
  unique : ∀ {x y}, (x, y) ∈ E → (y, x) ∉ E
  balance : ∀ x, (outgoing E x).card = (incoming E x).card

variable {E : Finset (V × V)} {G : SimpleGraph V}

theorem mem_outgoing_image (x y : V) :
    y ∈ (outgoing E x).image Prod.snd ↔ (x, y) ∈ E := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    rw [← (mem_filter.mp he).2]
    exact (mem_filter.mp he).1
  · exact fun h => mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem mem_incoming_image (x y : V) :
    y ∈ (incoming E x).image Prod.fst ↔ (y, x) ∈ E := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    rw [← (mem_filter.mp he).2]
    exact (mem_filter.mp he).1
  · exact fun h => mem_image.mpr ⟨(y, x), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem degrees_of_edges (edges : ∀ x y, G.Adj x y ↔ (x, y) ∈ E ∨ (y, x) ∈ E)
    (unique : ∀ {x y}, (x, y) ∈ E → (y, x) ∉ E) (x : V) :
    (outgoing E x).card + (incoming E x).card = G.degree x := by
  have eq : G.neighborFinset x =
      (outgoing E x).image Prod.snd ∪ (incoming E x).image Prod.fst := by
    ext y
    rw [mem_neighborFinset, edges, mem_union, mem_outgoing_image, mem_incoming_image]
  have sep : Disjoint ((outgoing E x).image Prod.snd) ((incoming E x).image Prod.fst) :=
    disjoint_left.mpr fun y hy hz =>
      unique ((mem_outgoing_image x y).mp hy) ((mem_incoming_image x y).mp hz)
  have out : Set.InjOn Prod.snd (outgoing E x : Set (V × V)) := by
    intro y hy z hz e
    simp only [mem_coe, outgoing, mem_filter] at hy hz
    exact Prod.ext (hy.2.trans hz.2.symm) e
  have inc : Set.InjOn Prod.fst (incoming E x : Set (V × V)) := by
    intro y hy z hz e
    simp only [mem_coe, incoming, mem_filter] at hy hz
    exact Prod.ext e (hy.2.trans hz.2.symm)
  rw [← card_neighborFinset_eq_degree, eq, card_union_of_disjoint sep, card_image_iff.mpr out,
    card_image_iff.mpr inc]

theorem Orients.degrees (h : Orients G E) (x : V) :
    (outgoing E x).card + (incoming E x).card = G.degree x :=
  degrees_of_edges h.edges h.unique x

end TotalColoring.Split
