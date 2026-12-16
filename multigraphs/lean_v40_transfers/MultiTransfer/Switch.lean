import MultiTotal.Basic

/-!
## Simultaneous changes to matchings with named edges

For each color remove the old matching on the used vertices and insert
a new one there. Closure under the old partners ensures that this
leaves every incidence outside the used set unchanged.
-/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E C : Type}

def switched [DecidableEq E] (G : Graph V E) (U : C → Finset E)
    (used : C → Finset V) (added : C → Finset E) (c : C) : Finset E :=
  ((U c).filter fun a => G.a a ∉ used c ∧ G.b a ∉ used c) ∪ added c

structure SwitchData (G : Graph V E) (U : C → Finset E)
    (used : C → Finset V) (added : C → Finset E) : Prop where
  old : ∀ c, G.Matching (U c)
  separate : Pairwise fun i j => Disjoint (U i) (U j)
  closed : ∀ c, ∀ a ∈ U c, G.a a ∈ used c ↔ G.b a ∈ used c
  inserted : ∀ c, G.Matching (added c)
  distinct : Pairwise fun i j => Disjoint (added i) (added j)
  fresh : ∀ i j, Disjoint (added i) (U j)
  support : ∀ c, ∀ a ∈ added c, G.a a ∈ used c ∧ G.b a ∈ used c

namespace SwitchData

variable [DecidableEq E] {G : Graph V E} {U added : C → Finset E} {used : C → Finset V}
    (h : SwitchData G U used added) {c : C} {x : V}

theorem inside_unconditional (hx : x ∈ used c) :
    G.star (switched G U used added c) x = G.star (added c) x := by
  ext a
  simp only [Graph.mem_star, switched, mem_union, mem_filter]
  constructor
  · rintro ⟨(⟨_, ha, hb⟩ | fresh), inc⟩
    · rcases inc with eq | eq
      · exact (ha (eq.symm ▸ hx)).elim
      · exact (hb (eq.symm ▸ hx)).elim
    · exact ⟨fresh, inc⟩
  · exact fun ha => ⟨.inr ha.1, ha.2⟩

include h

theorem outside (hx : x ∉ used c) :
    G.star (switched G U used added c) x = G.star (U c) x := by
  ext a
  simp only [Graph.mem_star, switched, mem_union, mem_filter]
  constructor
  · rintro ⟨(⟨ha, _⟩ | fresh), inc⟩
    · exact ⟨ha, inc⟩
    · obtain ⟨left, right⟩ := h.support c a fresh
      rcases inc with eq | eq
      · exact (hx (eq ▸ left)).elim
      · exact (hx (eq ▸ right)).elim
  · rintro ⟨ha, inc⟩
    refine ⟨.inl ⟨ha, ?_⟩, inc⟩
    have eq := h.closed c a ha
    rcases inc with left | right
    · have off : G.a a ∉ used c := fun hit => hx (left ▸ hit)
      exact ⟨off, mt eq.mpr off⟩
    · have off : G.b a ∉ used c := fun hit => hx (right ▸ hit)
      exact ⟨mt eq.mp off, off⟩

theorem star (c : C) (x : V) :
    G.star (switched G U used added c) x =
      if x ∈ used c then G.star (added c) x else G.star (U c) x := by
  split
  · exact inside_unconditional ‹_›
  · exact h.outside ‹_›

theorem inside (hx : x ∈ used c) :
    G.star (switched G U used added c) x = G.star (added c) x :=
  (h.star c x).trans (ite_eq_left hx)

theorem matching (c : C) : G.Matching (switched G U used added c) := by
  intro x
  by_cases hx : x ∈ used c
  · rw [h.inside hx]
    exact h.inserted c x
  · rw [h.outside hx]
    exact h.old c x

theorem pairwise : Pairwise fun i j =>
    Disjoint (switched G U used added i) (switched G U used added j) := by
  intro i j ne
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr
      ⟨(h.separate ne).mono (filter_subset _ _) (filter_subset _ _),
       (h.fresh j i).symm.mono_left (filter_subset _ _)⟩,
     disjoint_union_right.mpr
      ⟨(h.fresh i j).mono_right (filter_subset _ _), h.distinct ne⟩⟩

theorem misses (S : Finset V) (terminals : C → Finset V)
    (filled : ∀ c, ∀ x ∈ S, x ∈ used c →
      ((G.star (added c) x).Nonempty ↔ x ∉ terminals c))
    (sub : ∀ c, terminals c ⊆ used c)
    (starts : ∀ c, ∀ x ∈ S, ¬(G.star (U c) x).Nonempty → x ∈ used c)
    (c : C) (x : V) (hx : x ∈ S) :
    ¬(G.star (switched G U used added c) x).Nonempty ↔ x ∈ terminals c := by
  by_cases hit : x ∈ used c
  · rw [h.inside hit, filled c x hx hit, not_not]
  · rw [h.outside hit]
    exact ⟨fun miss => (hit (starts c x hx miss)).elim, fun term => (hit (sub c term)).elim⟩

end SwitchData
end
end MultiTotal.Walk
