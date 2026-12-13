import TotalColoring.SlotsTightPaint

/-!
# Simultaneous placement of all tight vertex slots

Edges with no assigned color are handled by distinct names within an
ordinary part or by disjoint palettes across two bipartite parts. Every
other edge between groups is handled by the simultaneous assignment.
The old vertex and edge colors are preserved.
-/

namespace TotalColoring.Paint

open Finset SimpleGraph Tight
open scoped Classical

variable {V I : Type} {X : I → Type} {G : SimpleGraph V} {d c r m : ℕ}
    (B : Paint G d) (F : (Σ i, X i) → Finset V) (name : ∀ i, X i → Fin (d + 2))

private theorem retained_colors (f : ∀ i, Equiv.Perm (X i)) (p q : Σ i, X i) (ne : p ≠ q)
    (guard : (p.1 = q.1 ∧ Function.Injective (name p.1)) ∨
      ∀ a b, name p.1 a ≠ name q.1 b) : paint name f p ≠ paint name f q := by
  rcases guard with ⟨eq, inj⟩ | cross
  · obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    change i = j at eq
    subst j
    intro same
    exact ne (congrArg (Sigma.mk i) ((f i).injective (inj same)))
  · exact cross _ _

variable [Fintype V] [DecidableEq V] [Fintype I] [∀ i, Fintype (X i)]
    [DecidableEq I] [∀ i, DecidableEq (X i)]

/-- The two column counts are the vertices hit by an edge of the
specified color and the vertices seeing that color at an old neighbor.
Only the groups must be uncolored initially. -/
theorem assign_tight
    (apart : ∀ p q v, v ∈ F p → v ∈ F q → p = q) (small : ∀ p, (F p).card ≤ 2)
    (blank : ∀ p v, v ∈ F p → B.vertex v = none)
    (indep : ∀ p x y, x ∈ F p → y ∈ F p → ¬G.Adj x y)
    (retained : ∀ p q x y, x ∈ F p → y ∈ F q → ∀ adj : G.Adj x y,
      B.edge ⟨s(x, y), adj⟩ = none →
      (p.1 = q.1 ∧ Function.Injective (name p.1)) ∨ ∀ a b, name p.1 a ≠ name q.1 b)
    (pos : 0 < c) (scale : c ≤ r) (two : 2 ≤ r)
    (size : ∀ i, 4 * r ≤ Fintype.card (X i) ∧ Fintype.card (X i) ≤ 6 * r)
    (cap : ∀ i a, (univ.filter fun s => name i s = a).card ≤ m)
    (miss : ∀ i a, ((part F i).filter fun v => B.incident v a).card +
      ((part F i).filter fun v => B.adjacentColor v a).card + 4 * c ≤ Fintype.card (X i))
    (each : ∀ p v, v ∈ F p → 1600 * m * (B.exposed v).card ≤ r)
    (all : ∀ i, 128 * m * (∑ v ∈ part F i, (B.exposed v).card) ≤ c^2) :
    ∃ (B' : Paint G d) (f : ∀ i, Equiv.Perm (X i)), B'.edge = B.edge ∧
      (∀ p v, v ∈ F p → B'.vertex v = some (paint name f p)) ∧
      (∀ v a, B.vertex v = some a → B'.vertex v = some a) ∧
      ∀ v, B'.vertex v = none ↔ B.vertex v = none ∧ ¬∃ p, v ∈ F p := by
  have col (i : I) (a : Fin (d + 2)) :
      ((part F i).filter fun v => a ∈ B.forbidden v).card + 4 * c ≤ Fintype.card (X i) := by
    apply le_trans _ (miss i a)
    apply Nat.add_le_add_right
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro v hv
    obtain ⟨mem, h⟩ := mem_filter.mp hv
    rcases (mem_filter.mp h).2 with one | two
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, one⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem, two⟩)
  obtain ⟨f, ok, clean⟩ := assign_of_vertices F name B.exposed B.forbidden
    apart small pos scale two size cap B.few_forbidden col each all
  have valid (p q x y) (hx : x ∈ F p) (hy : y ∈ F q) (adj : G.Adj x y) :
      paint name f p ≠ paint name f q := by
    have ne : p ≠ q := fun eq => indep p x y hx (eq.symm ▸ hy) adj
    by_cases h : B.edge ⟨s(x, y), adj⟩ = none
    · exact retained_colors name f p q ne (retained p q x y hx hy adj h)
    have swap : (⟨s(y, x), adj.symm⟩ : G.edgeSet) = ⟨s(x, y), adj⟩ := Subtype.ext Sym2.eq_swap
    exact clean p q x y ne hx hy (mem_filter.mpr ⟨mem_univ _, adj, .inl h⟩)
      (mem_filter.mpr ⟨mem_univ _, adj.symm, .inl (by rwa [swap])⟩)
  obtain ⟨B', edges, placed, keep⟩ := B.fill F (paint name f) apart ok valid
  refine ⟨B', f, edges, placed, ?_, ?_⟩
  · intro v a old
    refine (keep v ?_).trans old
    rintro ⟨p, hp⟩
    rw [blank p v hp] at old
    contradiction
  · intro v
    by_cases h : ∃ p, v ∈ F p
    · obtain ⟨p, hp⟩ := h
      rw [placed p v hp]
      simp [show ∃ p, v ∈ F p from ⟨p, hp⟩]
    · simp [keep v h, h]

end TotalColoring.Paint
