import MultiTotalNext.RoundReserve

/-! Section 9. Cut estimates from counts of internal named edges. -/

namespace MultiTotal.Walk

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)

theorem degree_sum_nat (H : Finset E) (U : Finset V) :
    (∑ x ∈ U, (G.star H x).card) =
      2 * (G.inside U ∩ H).card + (H ∩ G.boundary U).card := by
  have test (K : Finset E) : (H ∩ K).card = ∑ e ∈ H, if e ∈ K then 1 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  rw [G.sum_inc, inter_comm (G.inside U), test, test, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases ha : G.a e ∈ U <;> by_cases hb : G.b e ∈ U <;>
    simp [Graph.inside, Graph.boundary, ha, hb]

theorem degree_sum (H : Finset E) (U : Finset V) :
    (∑ x ∈ U, ((G.star H x).card : ℝ)) =
      2 * Factor.count G H U + ((H ∩ G.boundary U).card : ℝ) := by
  unfold Factor.count
  exact_mod_cast degree_sum_nat G H U

/-- Only the upper estimate on the internal reserve count is needed. -/
theorem transfer (H R : Finset E) (U : Finset V) {w a b : ℝ}
    (close : |Factor.count G R U - w * Factor.count G H U| ≤ a * U.card)
    (point : ∀ x ∈ U, w * (G.star H x).card ≤ (G.star R x).card + b) :
    w * ((H ∩ G.boundary U).card : ℝ) ≤
      ((R ∩ G.boundary U).card : ℝ) + (2 * a + b) * U.card := by
  have t := sum_le_sum (s := U) point
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, degree_sum, degree_sum] at t
  linarith only [t, (abs_le.mp close).2]

/-- Every new crossing edge has at least one endpoint in the deleted set. -/
theorem shed [DecidableEq V] (H : Finset E) (U T : Finset V) {d : ℕ}
    (sub : T ⊆ U) (deg : ∀ x ∈ T, (G.star H x).card ≤ d) :
    (H ∩ G.boundary (U \ T)).card ≤ (H ∩ G.boundary U).card + d * T.card := by
  have cover : H ∩ G.boundary (U \ T) ⊆ (H ∩ G.boundary U) ∪ T.biUnion (G.star H) := by
    intro e he
    obtain ⟨hit, cut⟩ := mem_inter.mp he
    by_cases ha : G.a e ∈ T
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨G.a e, ha, G.mem_star.mpr ⟨hit, Or.inl rfl⟩⟩)
    by_cases hb : G.b e ∈ T
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨G.b e, hb, G.mem_star.mpr ⟨hit, Or.inr rfl⟩⟩)
    refine mem_union_left _ (mem_inter.mpr ⟨hit, ?_⟩)
    simp only [Graph.boundary, mem_filter, mem_univ, true_and] at cut ⊢
    rw [← sdiff_union_of_subset sub]
    simpa only [mem_union, ha, hb, or_false] using cut
  refine ((card_le_card cover).trans (card_union_le _ _)).trans (Nat.add_le_add_left ?_ _)
  exact (card_biUnion_le.trans (sum_le_sum deg)).trans_eq (by simp [mul_comm])

end MultiTotal.Walk
