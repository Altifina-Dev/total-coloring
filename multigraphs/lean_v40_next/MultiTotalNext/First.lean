import MultiTotalNext.FirstContacts
import MultiTotal.Simple
import MultiTotal.Counts

/-!
# Lemmas 6.1 and 6.3 for named multigraphs

Take `β = r²` and `λ = α / 4`. Distinct neighbors are counted in
`G.underlying`. In an ordinary core S the retained edges are all names in
`G.inside S`. The unnormalized boundary estimates below count each name
separately. For other parts the contact estimate uses the actual retained
edges, so it also applies when the other ends lie in a paired part.
-/

namespace MultiTotal.Graph

open Finset SimpleGraph TotalColoring.Extraction TotalColoring.LargeCore
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    [DecidableRel G.underlying.Adj] {d : ℕ} {r α θ : ℝ}
    {A T : Finset (Finset V)} {S X : Finset V}

omit [Fintype V] [Fintype E] in
private theorem distinct_le (x : V) (S : Finset V) (M : Finset E)
    (keep : ∀ y ∈ S, x ≠ y → ∀ e, G.Inc x e → G.Inc y e → e ∈ M) :
    degreeTo G.underlying S x ≤ (G.star M x).card := by
  unfold degreeTo
  apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (s := G.star M x) (f := G.other x))
  apply card_le_card
  intro y hy
  obtain ⟨hs, ne, e, hx, hey⟩ := mem_filter.mp hy
  refine mem_image.mpr ⟨e, G.mem_star.mpr ⟨keep y hs ne e hx hey, hx⟩, ?_⟩
  unfold other
  split <;> grind [Inc]

theorem degree_underlying_le (x : V) : G.underlying.degree x ≤ G.deg x := by
  have h := G.distinct_le x univ univ (fun _ _ _ _ _ _ => mem_univ _)
  have eq : univ.filter (G.underlying.Adj x) = G.underlying.neighborFinset x := by
    ext y
    simp
  rw [degreeTo, eq, card_neighborFinset_eq_degree] at h
  exact_mod_cast h

omit [Fintype V] in
theorem distinct_inside_le {x : V} (hx : x ∈ S) :
    degreeTo G.underlying S x ≤ (G.star (G.inside S) x).card := by
  apply G.distinct_le
  intro y hy ne e ex ey
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  grind [Inc]

/-- Lemma 6.1. In particular `family.edge_bound` counts simple edges on
every set of order at most d disjoint from the chosen family. -/
theorem first_family (hG : G.delta ≤ d) (hd : 0 < d) (hr : 0 < r)
    (scale : 160 * r ≤ α) (small : α ≤ 1 / 4) :
    ∃ A : Finset (Finset V), FirstFamily G.underlying d r α A :=
  First.first_family G.underlying
    (fun x => (G.degree_underlying_le x).trans ((G.deg_le x).trans hG)) hd hr scale small

omit [Fintype V] in
theorem first_inside (h : FirstCore G.underlying d r α S) {x : V} (hx : x ∈ S) :
    (1 - α) * d ≤ ((G.star (G.inside S) x).card : ℝ) :=
  (h.inside x hx).trans (G.distinct_inside_le hx)

omit [Fintype V] in
theorem first_deficit (h : FirstCore G.underlying d r α S) :
    (∑ x ∈ S, ((d : ℝ) - (G.star (G.inside S) x).card)) ≤ 100 * r * d ^ 2 :=
  le_trans (sum_le_sum (fun _ hx => sub_le_sub_left (G.distinct_inside_le hx) (d : ℝ))) h.cut

theorem first_cut (hG : G.delta ≤ d) (h : FirstCore G.underlying d r α S) :
    ((G.boundary S).card : ℝ) ≤ 100 * r * d ^ 2 := by
  apply le_trans _ (G.first_deficit h)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, G.inside_twice]
  have count := G.sum_le_degree S hG
  rw [G.sum_inside] at count
  rw [le_sub_iff_add_le, ← Nat.cast_add, mul_comm (S.card : ℝ), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (by rwa [add_comm])

theorem exterior_contacts (hG : G.delta ≤ d) (M : Finset E)
    (away : ∀ e ∈ M, G.a e ∉ X ∧ G.b e ∉ X) (S : Finset V) :
    ∑ x ∈ X, degreeTo G.underlying S x ≤
      ∑ v ∈ S, ((d : ℝ) - (G.star M v).card) := by
  rw [sum_degreeTo_comm]
  apply sum_le_sum
  intro v _
  have bound := G.distinct_le v X (univ \ M) (by
    intro x hx _ e _ hi
    refine mem_sdiff.mpr ⟨mem_univ _, fun he => ?_⟩
    rcases hi with rfl | rfl
    · exact (away e he).1 hx
    · exact (away e he).2 hx)
  have split : G.star (univ \ M) v ∪ G.star M v = G.star univ v := by
    ext e
    by_cases h : e ∈ M <;> simp [h]
  have dis : Disjoint (G.star (univ \ M) v) (G.star M v) :=
    sdiff_disjoint.mono (filter_subset _ _) (filter_subset _ _)
  have total : (G.star (univ \ M) v).card + (G.star M v).card ≤ d := by
    rw [← card_union_of_disjoint dis, split]
    exact (G.deg_le v).trans hG
  apply le_sub_iff_add_le.mpr
  exact (add_le_add_left bound _).trans (by exact_mod_cast total)

/-- Build the contact bounds for the tight and small parts T. For the
first family the only input is the separation from the exterior X. -/
theorem first_contacts (hG : G.delta ≤ d) (family : FirstFamily G.underlying d r α A)
    (outside : ∀ S ∈ A, Disjoint X S)
    (sep : (T : Set (Finset V)).PairwiseDisjoint id) (away : ∀ S ∈ T, Disjoint X S)
    (extra : ∀ S ∈ T, S ∉ A → ∃ M : Finset E,
      (∀ e ∈ M, G.a e ∉ X ∧ G.b e ∉ X) ∧
        (∑ v ∈ S, ((d : ℝ) - (G.star M v).card)) ≤ 100 * r * d ^ 2) :
    First.Contacts G.underlying d r X T := by
  refine ⟨fun x => (G.degree_underlying_le x).trans ((G.deg_le x).trans hG), sep, away, ?_, ?_⟩
  · intro S hs
    by_cases h : S ∈ A
    · have kept (e : E) (he : e ∈ G.inside S) : G.a e ∉ X ∧ G.b e ∉ X := by
        obtain ⟨_, a, b⟩ := mem_filter.mp he
        exact ⟨disjoint_right.mp (outside S h) a, disjoint_right.mp (outside S h) b⟩
      exact (G.exterior_contacts hG _ kept S).trans (G.first_deficit (family.core S h))
    · obtain ⟨M, keep, low⟩ := extra S hs h
      exact (G.exterior_contacts hG M keep S).trans low
  · intro U sub cap
    exact family.exterior U cap (fun S hs => (outside S hs).mono_left sub)

omit [Fintype E] in
/-- Lemma 6.3 with the additional equality of neighborhoods used in the
exterior vertex coloring. Here θ is the contact threshold λ₀. -/
theorem holes (h : First.Contacts G.underlying d r X T)
    (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ r)
    (tiny : 100 * r ≤ θ ^ 3 / 100) (beta : r ^ 2 ≤ θ) (small : r ^ 2 ≤ 1)
    (large : 4 ≤ r ^ 2 * d) (x : V) :
    let J := constraint G.underlying d θ X T
    J.degree x ≤ d ∧ ((1 - r ^ 2 / 100) * d ≤ (J.degree x : ℝ) →
      J.neighborFinset x = X.filter (G.underlying.Adj x) ∧
      r ^ 2 * d ^ 2 / 4 ≤ ((missingPairs J (J.neighborFinset x)).card : ℝ)) := by
  let J := constraint G.underlying d θ X T
  refine ⟨(h.neighbors hd ht pos tiny x).2, fun high => ⟨?_,
    h.neighborhood hd ht pos tiny beta small large x high⟩⟩
  apply Subset.antisymm (h.original hd ht pos tiny beta x high)
  have hp : (0 : ℝ) < J.degree x := lt_of_lt_of_le
    (mul_pos (by linarith only [small]) (show (0 : ℝ) < d by positivity)) high
  have ne : 0 < (J.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact_mod_cast hp
  obtain ⟨y, hy⟩ := card_pos.mp ne
  have hx : x ∈ X := ((J.mem_neighborFinset x y).mp hy).1
  intro z hz
  obtain ⟨hz, adj⟩ := mem_filter.mp hz
  exact (J.mem_neighborFinset x z).mpr ⟨hx, hz, adj.ne, Or.inl adj⟩

end
end MultiTotal.Graph
