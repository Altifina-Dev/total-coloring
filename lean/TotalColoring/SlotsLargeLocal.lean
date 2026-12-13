import TotalColoring.SlotsLargeVertex

/-!
# Local vertex assignment in the ambient graph

For each vertex of an induced ordinary core, every neighbor outside the
core excludes at most two colors. One is on the joining edge and the
other is the neighbor's vertex color, if already fixed. All edges inside
the core are still blank. The vertex assignment below can therefore be
used at any stage in the sequential coloring of large cores.
-/

namespace TotalColoring.IndependentPairs

open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (M : IndependentPairs H) {d : ℕ}

/-- The saving from the selected pairs is needed only for vertices of
high degree. The coefficient ε plays the role of the manuscript's ε_j. -/
theorem color_with_savings (ban : W → Finset (Fin (d + 2))) {ε : ℝ} (pos : 0 < ε)
    (small : ε ≤ 1 / 5) (v : ℕ) (two : 2 ≤ v)
    (order : (Fintype.card W : ℝ) ≤ ε * d / 4 * v)
    (few : ∀ x, ((ban x).card : ℝ) ≤ ε * d / 2)
    (short : 4 * M.t ≤ d) (degree : ∀ x, H.degree x ≤ d)
    (rich : ∀ x ∉ M.paired, (1 - ε) * d ≤ (H.degree x : ℝ) →
      ε * d ≤ ((M.common x).card : ℝ)) :
    ∃ f : H.Coloring (Fin (d + 2)), (∀ x, f x ∉ ban x) ∧
      (∀ i, f (M.ends (i, false)) = f (M.ends (i, true))) ∧
      ∀ c, (univ.filter fun x => f x = c).card ≤ v := by
  let r := ⌊ε * d / 2⌋₊
  let k := ⌈ε * d / 4⌉₊
  have rsmall : (r : ℝ) ≤ ε * d / 2 := Nat.floor_le (by positivity)
  have ksmall : (k : ℝ) < ε * d / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have εd := mul_nonneg pos.le d0
  refine M.vertex_assignment ban r k v (fun x => Nat.le_floor (few x)) ?_ ?_ two ?_
  · have t : 4 * (M.t : ℝ) ≤ d := by exact_mod_cast short
    have h : 2 * (r : ℝ) + M.t < (d : ℝ) + 2 := by
      linarith only [t, rsmall, mul_le_mul_of_nonneg_right small d0, d0]
    exact_mod_cast h
  · intro x hx
    have h : (H.degree x : ℝ) + r + k ≤ (d : ℝ) + 2 + (M.common x).card := by
      by_cases high : (1 - ε) * d ≤ (H.degree x : ℝ)
      · have maxdeg : (H.degree x : ℝ) ≤ d := by exact_mod_cast degree x
        linarith only [maxdeg, rich x hx high, rsmall, ksmall, εd]
      · linarith only [high, rsmall, ksmall, εd, Nat.cast_nonneg (α := ℝ) (M.common x).card]
    exact_mod_cast h
  · have bound := order.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
      (Nat.cast_nonneg (α := ℝ) v))
    exact_mod_cast bound

/-- An induced copy of the core in a d-regular host, with all retained
edges uncolored. Outside vertex and edge colors are arbitrary partial
assignments. Every incident old color is respected. -/
theorem color_in_host [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (j : H.Copy G)
    (induced : ∀ x y, G.Adj (j x) (j y) → H.Adj x y)
    (vertex : V → Option (Fin (d + 2))) (edge : G.edgeSet → Option (Fin (d + 2)))
    (blank : ∀ e, edge (j.toLineGraphEmbedding e) = none)
    {α ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1 / 5) (thin : 4 * α ≤ ε)
    (v : ℕ) (two : 2 ≤ v) (order : (Fintype.card W : ℝ) ≤ ε * d / 4 * v)
    (short : 4 * M.t ≤ d) (degree : ∀ x, (1 - α) * d ≤ (H.degree x : ℝ))
    (rich : ∀ x ∉ M.paired, (1 - ε) * d ≤ (H.degree x : ℝ) →
      ε * d ≤ ((M.common x).card : ℝ)) :
    ∃ f : H.Coloring (Fin (d + 2)),
      (∀ x y, G.Adj (j x) y → y ∉ Set.range j → vertex y ≠ some (f x)) ∧
      (∀ x (e : G.edgeSet), j x ∈ e.val → edge e ≠ some (f x)) ∧
      (∀ i, f (M.ends (i, false)) = f (M.ends (i, true))) ∧
      ∀ c, (univ.filter fun x => f x = c).card ≤ v := by
  let inside (x : W) := (H.neighborFinset x).image (fun y => j y)
  let outside (x : W) := G.neighborFinset (j x) \ inside x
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
  have external (x : W) (y : V) (adj : G.Adj (j x) y) (hy : y ∉ Set.range j) :
      y ∈ outside x := by
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, ?_⟩
    intro h
    obtain ⟨z, _, eq⟩ := mem_image.mp h
    exact hy ⟨z, eq⟩
  let edgeColor (x : W) (y : V) :=
    if h : G.Adj (j x) y then (edge ⟨s(j x, y), h⟩).getD 0 else 0
  let ban (x : W) := (outside x).image (fun y => (vertex y).getD 0) ∪
    (outside x).image (edgeColor x)
  have few (x) : ((ban x).card : ℝ) ≤ ε * d / 2 := by
    have card : (ban x).card ≤ (outside x).card + (outside x).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have h : ((ban x).card : ℝ) ≤ (outside x).card + ((outside x).card : ℝ) := by
      exact_mod_cast card
    have deg : ((outside x).card : ℝ) + H.degree x = d := by exact_mod_cast count x
    linarith only [h, deg, degree x, mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨f, allowed, same, cap⟩ := M.color_with_savings ban pos small v two order few short
    (fun x => by have := count x; omega) rich
  refine ⟨f, ?_, ?_, same, cap⟩
  · intro x y adj hy eq
    exact allowed x (mem_union_left _ (mem_image.mpr ⟨y, external x y adj hy, by simp [eq]⟩))
  · intro x e hx eq
    obtain ⟨y, h⟩ := Sym2.mem_iff_exists.mp hx
    have adj : G.Adj (j x) y := G.mem_edgeSet.mp (h ▸ e.property)
    by_cases inside : y ∈ Set.range j
    · obtain ⟨z, rfl⟩ := inside
      let g : H.edgeSet := ⟨s(x, z), induced x z adj⟩
      have image : j.toLineGraphEmbedding g = e := Subtype.ext h.symm
      have old := blank g
      rw [image, eq] at old
      cases old
    · apply allowed x
      apply mem_union_right
      refine mem_image.mpr ⟨y, external x y adj inside, ?_⟩
      have edgeEq : (⟨s(j x, y), adj⟩ : G.edgeSet) = e := Subtype.ext h.symm
      simp only [edgeColor, dite_eq_left adj, edgeEq, eq, Option.getD_some]

end TotalColoring.IndependentPairs
