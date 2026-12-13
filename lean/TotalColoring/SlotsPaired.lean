import TotalColoring.SlotsPairedColor

/-!
# Local vertex assignment on a bipartite core

The host is regular and the retained edges have no colors yet.
A boundary neighbor can ban at most two colors at a core vertex.
Boundary edges with both endpoints in one part are also respected
when assigning the new vertex colors.
-/

namespace TotalColoring.Paired

open SimpleGraph Finset Overfull
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

theorem host_bans (reg : G.IsRegularOfDegree d) (j : H.Copy G)
    (vertex : V → Option (Fin (d + 2))) (edge : G.edgeSet → Option (Fin (d + 2)))
    (blank : ∀ e, edge (j.toLineGraphEmbedding e) = none) :
    ∃ ban : Fin n → Finset (Fin (d + 2)), (∀ x, H.degree x ≤ d) ∧
      (∀ x, (ban x).card + 2 * H.degree x ≤ 2 * d) ∧
      (∀ x, (univ.filter fun y => G.Adj (j x) (j y) ∧ ¬H.Adj x y).card + H.degree x ≤ d) ∧
      ∀ f : Fin n → Fin (d + 2), (∀ x, f x ∉ ban x) →
        (∀ x y, G.Adj (j x) y → y ∉ Set.range j → vertex y ≠ some (f x)) ∧
        ∀ x (e : G.edgeSet), j x ∈ e.val → edge e ≠ some (f x) := by
  let inside (x : Fin n) := (H.neighborFinset x).image (fun y => j y)
  let outside (x : Fin n) := G.neighborFinset (j x) \ inside x
  have sub (x) : inside x ⊆ G.neighborFinset (j x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact (G.mem_neighborFinset _ _).mpr (j.toHom.map_adj ((H.mem_neighborFinset _ _).mp hy))
  have count (x) : (outside x).card + H.degree x = d := by
    have h := card_sdiff_add_card_eq_card (sub x)
    unfold inside at h
    rw [card_image_of_injective _ (show Function.Injective (fun y => j y) from j.injective),
      H.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree, reg (j x)] at h
    exact h
  have external (x : Fin n) (y : V) (adj : G.Adj (j x) y) (hy : y ∉ Set.range j) :
      y ∈ outside x := by
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, ?_⟩
    intro h
    obtain ⟨z, _, eq⟩ := mem_image.mp h
    exact hy ⟨z, eq⟩
  let edgeColor (x : Fin n) (y : V) :=
    if h : G.Adj (j x) y then (edge ⟨s(j x, y), h⟩).getD 0 else 0
  let ban (x : Fin n) := (outside x).image (fun y => (vertex y).getD 0) ∪
    (outside x).image (edgeColor x)
  refine ⟨ban, fun x => by have := count x; omega, ?_, ?_, ?_⟩
  · intro x
    have card : (ban x).card ≤ (outside x).card + (outside x).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have := count x
    omega
  · intro x
    let T := univ.filter fun y => G.Adj (j x) (j y) ∧ ¬H.Adj x y
    have le : T.image (fun y => j y) ⊆ outside x := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨adj, nonadj⟩ := (mem_filter.mp hy).2
      refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, ?_⟩
      intro mem
      obtain ⟨u, hu, eq⟩ := mem_image.mp mem
      obtain rfl := j.injective eq
      exact nonadj ((H.mem_neighborFinset _ _).mp hu)
    have h := card_le_card le
    rw [card_image_of_injective _ (show Function.Injective (fun y => j y) from j.injective)] at h
    exact (Nat.add_le_add_right h _).trans_eq (count x)
  intro f allowed
  constructor
  · intro x y adj hy eq
    exact allowed x (mem_union_left _ (mem_image.mpr ⟨y, external x y adj hy, by simp [eq]⟩))
  · intro x e hx eq
    obtain ⟨y, h⟩ := Sym2.mem_iff_exists.mp hx
    have adj : G.Adj (j x) y := G.mem_edgeSet.mp (h ▸ e.property)
    by_cases retained : y ∈ inside x
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp retained
      let g : H.edgeSet := ⟨s(x, z), (H.mem_neighborFinset _ _).mp hz⟩
      have image : j.toLineGraphEmbedding g = e := Subtype.ext h.symm
      have old := blank g
      rw [image, eq] at old
      cases old
    · apply allowed x
      apply mem_union_right
      refine mem_image.mpr ⟨y, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, retained⟩, ?_⟩
      have edgeEq : (⟨s(j x, y), adj⟩ : G.edgeSet) = e := Subtype.ext h.symm
      simp only [edgeColor, dite_eq_left adj, edgeEq, eq, Option.getD_some]

/-- The order and density conditions give a matching before any colors
are picked. The parameter k is supplied by the discrepancy totals. -/
theorem vertex_assignment (reg : G.IsRegularOfDegree d) (i : H.Copy G)
    (vertex : V → Option (Fin (d + 2))) (edge : G.edgeSet → Option (Fin (d + 2)))
    (blank : ∀ e, edge (i.toLineGraphEmbedding e) = none)
    {A B : Finset (Fin n)} (fits : (CoreShape.bipartite A B).fits H)
    (cross : ∀ x ∈ A, ∀ y ∈ B, G.Adj (i x) (i y) → H.Adj x y)
    (large : 100 ≤ d) {K α : ℝ} (pos : 0 < K) (thin : α ≤ 1 / 100)
    (degree : ∀ x, (1 - α) * d ≤ (H.degree x : ℝ))
    {j : ℕ} (size : d ≤ j * (min A.card B.card - d)) (small : 10 * α * j ≤ 1)
    (order : ((max A.card B.card : ℕ) : ℝ) ≤ K * d)
    {k : ℕ} (need : 100 * k ≤ 55 * d + max A.card B.card) :
    ∃ c : H.Coloring (Fin (d + 2)),
      (∀ x y, G.Adj (i x) y → y ∉ Set.range i → vertex y ≠ some (c x)) ∧
      (∀ x (e : G.edgeSet), i x ∈ e.val → edge e ≠ some (c x)) ∧
      (∀ x y, G.Adj (i x) (i y) → c x ≠ c y) ∧ Coverage A B ⌈40 * K⌉₊ k c := by
  obtain ⟨ban, maxdeg, count, bound, allow⟩ := host_bans H reg i vertex edge blank
  have few (x) : ((ban x).card : ℝ) ≤ (d : ℝ) / 50 := by
    have le : ((ban x).card : ℝ) + 2 * H.degree x ≤ 2 * (d : ℝ) := by exact_mod_cast count x
    linarith only [le, degree x, mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α := ℝ) d)]
  have bigger : d < min A.card B.card := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, mul_zero] at size
    omega
  have gap : d < max A.card B.card := by omega
  have slack : 10 * α * d ≤ ((max A.card B.card : ℕ) : ℝ) - d := by
    have jp : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega, zero_mul] at size
      omega
    have up := size.trans (Nat.mul_le_mul_left j
      (show min A.card B.card - d ≤ max A.card B.card - d by omega))
    have cast : (d : ℝ) ≤ (j : ℝ) * ((max A.card B.card - d : ℕ) : ℝ) :=
      by exact_mod_cast up
    rw [Nat.cast_sub gap.le] at cast
    apply le_of_mul_le_mul_left _ (by exact_mod_cast jp : (0 : ℝ) < j)
    linarith only [cast, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) d)]
  have cap := Nat.le_ceil (40 * K)
  have v : 0 < ⌈40 * K⌉₊ := by
    exact_mod_cast (show (0 : ℝ) < ⌈40 * K⌉₊ by linarith only [cap, pos])
  have budget : ((max A.card B.card : ℕ) : ℝ) ≤ (d : ℝ) / 40 * ⌈40 * K⌉₊ := by
    linarith only [order, mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α := ℝ) d)]
  let extra (x : Fin n) := univ.filter fun y => G.Adj (i x) (i y) ∧ ¬H.Adj x y
  have symm (x y) (hy : y ∈ extra x) : x ∈ extra y := by
    obtain ⟨adj, non⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, adj.symm, fun h => non h.symm⟩
  have irrf (x) : x ∉ extra x := fun h => (mem_filter.mp h).2.1.ne rfl
  have no (x) (hx : x ∈ A) (y) (hy : y ∈ B) : y ∉ extra x :=
    fun h => (mem_filter.mp h).2.2 (cross x hx y hy (mem_filter.mp h).2.1)
  have sparse (x) : ((extra x).card : ℝ) ≤ (d : ℝ) / 100 := by
    have le : ((extra x).card : ℝ) + H.degree x ≤ (d : ℝ) := by exact_mod_cast bound x
    linarith only [le, degree x, mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨c, ok, proper, cover⟩ := color_with_bans H fits ban large extra symm irrf no sparse
    few thin maxdeg degree gap slack need v budget
  refine ⟨c, (allow c ok).1, (allow c ok).2, ?_, cover⟩
  intro x y adj
  by_cases kept : H.Adj x y
  · exact c.valid kept
  · exact proper x y (mem_filter.mpr ⟨mem_univ _, adj, kept⟩)

end TotalColoring.Paired
