import MultiTotalNext.FirstBounds

/-! Order and discrepancy estimates for enlarged parts, in Sections 6 and 14.
All statements about the balance of a pair of shores use actual edge counts. -/

namespace MultiTotal

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {d t : ℕ} {b ρ a : ℝ}

namespace Graph

/-- In a bipartite core the two shores count the same retained edges.
A one-sided budget bounds the excess order of that shore. -/
theorem shore_balance (hG : G.delta ≤ d) (hd : 0 < d) {S T : Finset V}
    (cut : ∑ x ∈ S, ((d : ℝ) - G.edgeTo T x) ≤ b * d ^ 2) :
    (S.card : ℝ) - T.card ≤ b * d := by
  have cap : ∑ y ∈ T, G.edgeTo S y ≤ (T.card : ℝ) * d := by
    calc
      _ ≤ ∑ _y ∈ T, (d : ℝ) := sum_le_sum fun y _ =>
        (G.edgeTo_le_deg S y).trans (Nat.cast_le.mpr ((G.deg_le y).trans hG))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, G.sum_edgeTo_comm] at cut
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by positivity)
  linarith only [cut, cap]

variable [DecidableRel G.underlying.Adj]

theorem many_neighbors (hm : G.mu ≤ t) (ht : 0 < t) (scale : 10 * (t : ℝ) * a ≤ 1)
    {x : V} {S : Finset V} (lo : (8 / 10 : ℝ) * d ≤ G.edgeTo S x) :
    8 * a * d ≤ degreeTo G.underlying S x := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t by positivity)
  linarith only [lo, G.edgeTo_le_multiple hm S x, mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg d)]

end Graph

namespace Absorption

variable [DecidableRel G.underlying.Adj] (P : Absorption V I)

theorem imbalance (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b) (i : I) :
    |((P.enlarged G d i).card : ℝ) - (P.enlarged G d (P.paired i)).card| ≤ 3 * b * d := by
  have one (j : I) : ((P.enlarged G d j).card : ℝ) - (P.enlarged G d (P.paired j)).card ≤
      3 * b * d := by
    apply Graph.shore_balance hG hd
    refine le_trans (sum_le_sum ?_) (P.boundary_budget hG hd low j)
    intro x hx
    rw [P.retained_degree hG hd hx]
  have rev := one (P.paired i)
  rw [P.back i] at rev
  exact abs_sub_le_iff.mpr ⟨one i, rev⟩

/-- An arbitrary original upper bound on the larger shore. -/
theorem upper_order (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b) {i : I}
    {c : ℝ} (le : ((P.part i).card : ℝ) ≤ c * d) :
    ((P.enlarged G d i).card : ℝ) ≤ (c + 2 * b) * d := by
  linarith only [P.enlarged_size hG hd low i, le]

theorem tight_order (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b)
    (margin : 2 * b ≤ ρ) (pos : 0 ≤ b) {i : I}
    (le : ((P.part i).card : ℝ) ≤ (1 + ρ) * d)
    (ge : (1 - ρ) * d ≤ max ((P.part i).card : ℝ) (P.part (P.paired i)).card) :
    |((P.enlarged G d i).card : ℝ) - d| ≤ 2 * ρ * d := by
  have bal := Graph.shore_balance hG hd (low (P.paired i))
  rw [P.back i] at bal
  have grow := (Nat.cast_le (α := ℝ)).mpr (card_le_card (P.old_sub G d i))
  have small := mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α := ℝ) d)
  have zero := mul_nonneg pos (Nat.cast_nonneg (α := ℝ) d)
  apply abs_le.mpr
  constructor
  · rcases le_max_iff.mp ge with gl | gr <;> linarith
  · linarith only [small, P.upper_order hG hd low le]

theorem small_order (hG : G.delta ≤ d) (hd : 0 < d) (hm : G.mu ≤ 2) (low : P.Budget G d b)
    (margin : 4 * b ≤ ρ) {i : I} (ne : (P.part (P.paired i)).Nonempty)
    (degree : ∀ x ∈ P.part (P.paired i), (98 / 100 : ℝ) * d ≤ G.edgeTo (P.part i) x)
    (le : ((P.part i).card : ℝ) ≤ (1 - ρ) * d) :
    49 / 100 * (d : ℝ) ≤ (P.enlarged G d i).card ∧
      ((P.enlarged G d i).card : ℝ) ≤ (1 - ρ / 2) * d := by
  obtain ⟨x, hx⟩ := ne
  have mult := (degree x hx).trans (G.edgeTo_le_multiple hm _ _)
  norm_num at mult
  have bound := (degreeTo_le_card G.underlying (P.part i) x).trans
    (Nat.cast_le.mpr (card_le_card (P.old_sub G d i)))
  exact ⟨by linarith only [mult, bound], by
    linarith only [P.upper_order hG hd low le, mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg d)]⟩

theorem fixed_lower (hm : G.mu ≤ t) (ht : 0 < t) (scale : 10 * (t : ℝ) * a ≤ 1)
    {i : I} (ne : (P.part (P.paired i)).Nonempty)
    (degree : ∀ x ∈ P.part (P.paired i), (8 / 10 : ℝ) * d ≤ G.edgeTo (P.part i) x) :
    8 * a * d ≤ ((P.enlarged G d i).card : ℝ) := by
  obtain ⟨x, hx⟩ := ne
  exact (Graph.many_neighbors hm ht scale (degree x hx)).trans
    ((degreeTo_le_card _ _ _).trans (Nat.cast_le.mpr (card_le_card (P.old_sub G d i))))

theorem fixed_small_score (hG : G.delta ≤ d) (hd : 0 < d) (hm : G.mu ≤ t) (low : P.Budget G d b)
    {i : I} (test : P.tested i) (tight : ¬ P.tight i) (small : 2 * (t : ℝ) * b ≤ P.threshold i)
    {x : V} (hx : x ∈ P.exterior G d) :
    G.edgeTo (P.enlarged G d i) x ≤ (1 - P.threshold i) * d := by
  have miss : ¬ P.qualifies G d i x := (mem_filter.mp hx).2 i
  simp only [qualifies, score, test, tight, ite_false, true_and, not_le] at miss
  rw [enlarged, G.edgeTo_union (P.old_added G d i i)]
  have add := (degreeTo_le_card G.underlying _ x).trans (P.added_size hG hd low i)
  have mult := (G.edgeTo_le_multiple hm (P.added G d i) x).trans
    (mul_le_mul_of_nonneg_left add (Nat.cast_nonneg _))
  linarith only [miss, mult, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d)]

end Absorption

end
end MultiTotal
