import MultiTotalNext.PadSelected
import MultiTotalNext.Extraction

/-!
## Density on unions of paired parts and exterior vertices

A selected core belongs to the union exactly when its original vertices
belong to it. Each original side is nonempty, and a single vertex of an
enlarged side forces both enlarged sides into the union.
-/

namespace MultiTotal.Graph.Extraction

open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction D n N J α r a β γ) (T : X.later.Tests)

local notation "P" => X.later.hostParts T X.bound X.positive X.first

private theorem both_sides (i : X.later.idx) :
    X.later.part i ∪ X.later.part (X.later.pair i) = i.val.1.val := by
  rw [X.later.pair_part, Selection.part]
  cases i.val.2
  · exact (X.later.data i.val.1).total
  · exact (union_comm _ _).trans (X.later.data i.val.1).total

variable (U : Finset V)

theorem whole_decomposition
    (away : ∀ i : ↥X.A ⊕ X.later.idx, (P).opposite i = i → Disjoint U ((P).part i))
    (whole : ∀ i : ↥X.A ⊕ X.later.idx, (P).opposite i ≠ i →
      (P).part i ∪ (P).part ((P).opposite i) ⊆ U ∨
      Disjoint ((P).part i ∪ (P).part ((P).opposite i)) U) :
    ∃ R : Finset (Finset V), U = X.later.enlarged_union T R ∪ U.filter (P).exterior := by
  have hit (i : X.later.idx) {x : V} (hx : x ∈ U)
      (hi : x ∈ (X.later.absorb T).enlarged G D i) :
      (X.later.absorb T).enlarged G D i ⊆ U ∧ i.val.1.val ⊆ U := by
    have ne : (P).opposite (.inr i) ≠ .inr i :=
      fun eq => disjoint_left.mp (away _ eq) hx hi
    have sub := (whole _ ne).resolve_right (fun dis =>
      disjoint_left.mp dis (mem_union_left _ hi) hx)
    obtain ⟨left, right⟩ := union_subset_iff.mp sub
    refine ⟨left, ?_⟩
    rw [← X.both_sides i]
    exact union_subset (((X.later.absorb T).old_sub G D i).trans left)
      (((X.later.absorb T).old_sub G D (X.later.pair i)).trans right)
  let R := X.later.cores.filter fun S => S ⊆ U
  refine ⟨R, subset_antisymm ?_ (union_subset ?_ (filter_subset _ _))⟩
  · intro x hx
    by_cases out : (P).exterior x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, out⟩)
    obtain ⟨i, hi⟩ := not_forall.mp out
    have hix := not_not.mp hi
    rcases i with s | i
    · exact (disjoint_left.mp (away (.inl s) rfl) hx hix).elim
    · have hR : i.val.1.val ∈ R := mem_filter.mpr ⟨i.val.1.property, (hit i hx hix).2⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hR⟩, hix⟩)
  · intro x hx
    obtain ⟨i, hR, hi⟩ := mem_biUnion.mp hx
    have core : i.val.1.val ⊆ U := (mem_filter.mp (mem_filter.mp hR).2).2
    obtain ⟨y, hy⟩ := card_pos.mp ((X.later.data i.val.1).positive i.val.2)
    exact (hit i (core (X.later.part_sub i hy)) ((X.later.absorb T).old_sub G D i hy)).1 hi

theorem whole_density
    (away : ∀ i : ↥X.A ⊕ X.later.idx, (P).opposite i = i → Disjoint U ((P).part i))
    (whole : ∀ i : ↥X.A ⊕ X.later.idx, (P).opposite i ≠ i →
      (P).part i ∪ (P).part ((P).opposite i) ⊆ U ∨
      Disjoint ((P).part i ∪ (P).part ((P).opposite i)) U)
    (small : U.card ≤ N * D)
    (many : γ * D / 4 ≤ ((U.filter (P).exterior).card : ℝ)) :
    2 * ((G.inside U).card : ℝ) ≤ (1 - β) * D * U.card := by
  rcases U.eq_empty_or_nonempty with empty | ne
  · subst U
    simp [MultiTotal.Graph.inside]
  obtain ⟨R, eq⟩ := X.whole_decomposition T U away whole
  have sub : U.filter (P).exterior ⊆ (X.later.absorb T).exterior G D := by
    intro x hx
    have out := (mem_filter.mp hx).2
    exact (X.later.host_exterior T x).mpr
      ⟨fun S hS => out (.inl ⟨S, hS⟩), fun i => out (.inr i)⟩
  have gap := X.later.union_gap T R sub many (by rwa [← eq]) (by rwa [← eq])
  rwa [← eq] at gap

end MultiTotal.Graph.Extraction
