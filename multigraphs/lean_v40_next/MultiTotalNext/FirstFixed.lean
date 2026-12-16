import MultiTotalNext.FirstCombined
import MultiTotalNext.FirstOrders
import MultiTotalNext.FirstShort

/-!
# Grouped cores and walks in Proposition 14.1

Use a = 1/(10t) for maximum multiplicity t. The estimates are uniform in
the order of the host and use the original parts to count middle edges.
-/

namespace MultiTotal

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {q d t : ℕ} {a r α b : ℝ}

namespace RetainedCore

theorem fixed_first_walks (C : RetainedCore G q) (induced : C.edges = G.inside C.vertices)
    (ordinary : C.shape = .ordinary) (core : FirstCore G.underlying d r α C.vertices)
    (width : 100 * r ≤ 1 / 20) (loss : α ≤ 1 / 20) (pos : 0 ≤ a) (small : a ≤ 1 / 40)
    (u v : ↥C.vertices) :
    a ^ 2 * (C.shape.size : ℝ) ^ 2 ≤ C.graph.namedWalkCount 3 u v := by
  apply le_trans _ (C.first_walks induced ordinary core width loss u v)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [pow_le_pow_left₀ pos small 2]

end RetainedCore

namespace Graph

omit [Fintype E] in
theorem first_ungrouped {S : Finset V} (core : FirstCore G.underlying d r α S)
    (width : 100 * r ≤ 1 / 20) (hd : 0 < d) :
    52 / 100 * (d : ℝ) < S.card := by
  have pos : (0 : ℝ) < d := by positivity
  linarith only [pos, (abs_le.mp core.size).1, mul_le_mul_of_nonneg_right width pos.le]

end Graph

namespace Absorption

variable (P : Absorption V I)

def Grouped (d : ℕ) (i : I) : Prop :=
  max ((P.part i).card : ℝ) (P.part (P.paired i)).card ≤ 52 / 100 * d

theorem grouped_pair (d : ℕ) (i : I) : P.Grouped d (P.paired i) ↔ P.Grouped d i := by
  rw [Grouped, Grouped, P.back i, max_comm]

variable [Fintype V]

theorem grouped_size (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b)
    (small : 2 * b ≤ 1 / 100) {i : I} (grouped : P.Grouped d i) :
    max ((P.enlarged G d i).card : ℝ) (P.enlarged G d (P.paired i)).card ≤ 53 / 100 * d := by
  obtain ⟨hl, hr⟩ := max_le_iff.mp grouped
  have margin := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) d)
  exact max_le (by linarith only [P.upper_order hG hd low hl, margin])
    (by linarith only [P.upper_order hG hd low hr, margin])

omit [Fintype V] in
theorem ungrouped_size {i : I} (large : ¬ P.Grouped d i) :
    52 / 100 * (d : ℝ) < max ((P.enlarged G d i).card : ℝ)
      (P.enlarged G d (P.paired i)).card := by
  apply lt_of_lt_of_le (lt_of_not_ge large)
  exact max_le_max (Nat.cast_le.mpr (card_le_card (P.old_sub G d i)))
    (Nat.cast_le.mpr (card_le_card (P.old_sub G d (P.paired i))))

theorem fixed_walks (C : RetainedCore G q) {i : I}
    (vertices : C.vertices = P.enlarged G d i ∪ P.enlarged G d (P.paired i))
    (keep : C.edges = P.retained G d i)
    (hG : G.delta ≤ d) (hm : G.mu ≤ t) (ht : 0 < t)
    (pos : 0 < a) (scale : 10 * (t : ℝ) * a ≤ 1) (hd : 1 ≤ a ^ 2 * d)
    (initial : ∀ j, ∀ x ∈ P.part j, (1 - 2 / 10 : ℝ) * d ≤ G.edgeTo (P.part (P.paired j)) x)
    (cutoff : ∀ j, P.tested j → 2 * P.threshold j ≤ 2 / 10)
    (few : ((G.gaps (P.part i) (P.part (P.paired i))).card : ℝ) ≤ a ^ 2 * d ^ 2)
    (size : (C.shape.size : ℝ) ≤ 2 * d)
    (x y : ↥C.vertices) (hx : x.val ∈ P.enlarged G d i)
    (hy : y.val ∈ P.enlarged G d (P.paired i)) :
    a ^ 2 * (C.shape.size : ℝ) ^ 2 ≤ C.graph.namedWalkCount 3 x y := by
  have count := C.middle_pairs vertices keep (P.old_sub G d i) (P.old_sub G d (P.paired i)) hx hy
  have many (j : I) (z : V) (hz : z ∈ P.enlarged G d j) :
      8 * a * d ≤ degreeTo G.underlying (P.part (P.paired j)) z := by
    refine Graph.many_neighbors hm ht scale ?_
    convert P.degree_original (initial j) (cutoff _) z hz using 1
    ring
  have start := many i x.val hx
  have finish := many (P.paired i) y.val hy
  rw [P.back i] at finish
  have product := mul_le_mul finish start (by positivity) (degreeTo_nonneg _ _ _)
  have diagonal := (G.degreeTo_le_edges (P.part i) y.val).trans
    ((G.edgeTo_le_deg _ _).trans (Nat.cast_le.mpr ((G.deg_le _).trans hG)))
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2)
    (sq_nonneg a)
  linarith only [count, product, few, diagonal, cap,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg d), Nat.cast_nonneg (α := ℝ) d]

end Absorption

end
end MultiTotal
