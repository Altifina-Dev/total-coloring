import TotalColoring.SlotsTightScale

/-!
# Tight groups in the host graph

The input uses bounds on the retained degrees, total boundary sizes
and old colors. The output realizes every prescribed vertex slot, keeps
the outside colors, and leaves exactly the other uncolored vertices
for the subsequent assignment in the large pieces.
-/

namespace TotalColoring.Paint

open Finset SimpleGraph Tight
open scoped Classical

variable {V I : Type} {X : I → Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {d m : ℕ} (B : Paint G d)

omit [DecidableEq V] in
private theorem mem_exposed {x y : V} (h : y ∈ B.exposed x) :
    ∃ adj : G.Adj x y, B.edge ⟨s(x, y), adj⟩ ≠ none ∨ B.vertex y ≠ none :=
  (mem_filter.mp h).2

/-- Every exposed neighbor lies outside the retained neighborhood.
In particular, the bound applies when two vertices of one bipartite
part are joined by a painted edge. -/
theorem exposed_le [DecidableRel G.Adj] {W : Type} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (j : H.Copy G) (reg : G.IsRegularOfDegree d)
    (blank : ∀ e, B.edge (j.toLineGraphEmbedding e) = none)
    (empty : ∀ x, B.vertex (j x) = none) (x : W) :
    (B.exposed (j x)).card + H.degree x ≤ d := by
  let R := (H.neighborFinset x).image (fun y => j y)
  have size : R.card = H.degree x := by
    unfold R
    rw [card_image_of_injective _ (show Function.Injective (fun y => j y) from j.injective),
      H.card_neighborFinset_eq_degree]
  have sub : B.exposed (j x) ∪ R ⊆ G.neighborFinset (j x) := by
    intro v hv
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_union.mp hv with outside | inside
    · exact (B.mem_exposed outside).choose
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp inside
      exact j.toHom.map_adj ((H.mem_neighborFinset _ _).mp hy)
  have dis : Disjoint (B.exposed (j x)) R := by
    apply Finset.disjoint_left.mpr
    intro v hv inside
    obtain ⟨y, hy, rfl⟩ := mem_image.mp inside
    obtain ⟨adj, bad | old⟩ := B.mem_exposed hv
    · exact bad (blank ⟨s(x,y), (H.mem_neighborFinset _ _).mp hy⟩)
    · exact old (empty y)
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis, size, G.card_neighborFinset_eq_degree, reg (j x)] at bound
  exact bound

variable [Fintype I] [∀ i, Fintype (X i)] [DecidableEq I] [∀ i, DecidableEq (X i)]
    (F : (Σ i, X i) → Finset V) (name : ∀ i, X i → Fin (d + 2)) {μ u w : ℝ}

/-- Simultaneous placement under the real bounds of Section 10.
The incident-color error is allowed to be as large as u d / 8. -/
theorem assign_tight_of_bounds (h : PlacementScale d m μ u w)
    (apart : ∀ p q v, v ∈ F p → v ∈ F q → p = q) (small : ∀ p, (F p).card ≤ 2)
    (blank : ∀ p v, v ∈ F p → B.vertex v = none)
    (indep : ∀ p x y, x ∈ F p → y ∈ F p → ¬G.Adj x y)
    (retained : ∀ p q x y, x ∈ F p → y ∈ F q → ∀ adj : G.Adj x y,
      B.edge ⟨s(x, y), adj⟩ = none →
      (p.1 = q.1 ∧ Function.Injective (name p.1)) ∨ ∀ a b, name p.1 a ≠ name q.1 b)
    (size : ∀ i, |(Fintype.card (X i) : ℝ) - d| ≤ 100 * w * d)
    (cap : ∀ i a, (univ.filter fun s => name i s = a).card ≤ m)
    (edges : ∀ i a, (((part F i).filter fun v => B.incident v a).card : ℝ) ≤
      200 * w * d + u * d / 8)
    (old : ∀ i a, (((part F i).filter fun v => B.adjacentColor v a).card : ℝ) ≤ (1 - u / 2) * d)
    (degree : ∀ p v, v ∈ F p → ((B.exposed v).card : ℝ) ≤ μ * d)
    (total : ∀ i, (∑ v ∈ part F i, ((B.exposed v).card : ℝ)) ≤ 100 * w * (d : ℝ)^2) :
    ∃ (B' : Paint G d) (f : ∀ i, Equiv.Perm (X i)), B'.edge = B.edge ∧
      (∀ p v, v ∈ F p → B'.vertex v = some (paint name f p)) ∧
      (∀ v a, B.vertex v = some a → B'.vertex v = some a) ∧
      ∀ v, B'.vertex v = none ↔ B.vertex v = none ∧ ¬∃ p, v ∈ F p := by
  obtain ⟨c, r, pos, scale, two, count, col, row, sum⟩ := h.bounds
  apply B.assign_tight F name apart small blank indep retained pos scale two
    (fun i => count _ (size i)) cap (fun i a => col _ _ _ (size i) (edges i a) (old i a))
    (fun p v hv => row _ (degree p v hv))
  intro i
  apply sum
  rw [Nat.cast_sum]
  exact total i

end TotalColoring.Paint
