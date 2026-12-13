import TotalColoring.ExtractionCuts
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# The dense input and its bipartite double cover

Here `r²` is the initial density deficit and `L` is the order scale.
Deleting vertices with deficit above `rd` gives the minimum degree needed
for the partition lemma. We apply that lemma to the actual bipartite double
cover of the induced graph on the surviving vertices.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {d : ℕ} {L r : ℝ}

/-- The vertex losses and degree bounds after the initial deletion. -/
structure Trimmed (d : ℕ) (L r : ℝ) (S : Finset V) : Prop where
  nonempty : S.Nonempty
  loss : (Fintype.card V : ℝ) ≤ S.card + L * r * d
  lower : ∀ x : S, (1 - 2 * L * r) * d ≤ (G.induce (S : Set V)).degree x
  upper : ∀ x : S, (G.induce (S : Set V)).degree x ≤ d

theorem trim_dense [Nonempty V] (hd : 0 < d) (hl : 1 ≤ L) (hr : 0 < r)
    (small : L * r ≤ 1 / 40) (cap : ∀ x, G.degree x ≤ d)
    (order : (Fintype.card V : ℝ) ≤ L * d)
    (dense : (1 - r ^ 2) * d * Fintype.card V ≤ 2 * (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset V, Trimmed G d L r S := by
  let B := univ.filter fun x => r * d < (d : ℝ) - G.degree x
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have main : (B.card : ℝ) * (r * d) ≤ r ^ 2 * d * Fintype.card V := by
    calc
      _ = ∑ _x ∈ B, r * d := by simp
      _ ≤ ∑ x ∈ B, ((d : ℝ) - G.degree x) :=
        sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
      _ ≤ ∑ x : V, ((d : ℝ) - G.degree x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B) fun x _ _ =>
          sub_nonneg.mpr (by exact_mod_cast cap x)
      _ ≤ _ := by
        have degree : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        rw [sum_sub_distrib, degree, sum_const, card_univ, nsmul_eq_mul]
        linarith only [dense]
  have few : (B.card : ℝ) ≤ r * Fintype.card V := by
    apply le_of_mul_le_mul_right _ (show 0 < r * d by positivity)
    linarith only [main]
  have loss : (B.card : ℝ) ≤ L * r * d := by
    linarith only [few, mul_le_mul_of_nonneg_left order hr.le]
  have rr : r ≤ L * r := by linarith only [mul_le_mul_of_nonneg_right hl hr.le]
  have proper : B.card < Fintype.card V := by
    have h : r < 1 := by linarith
    have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    exact_mod_cast few.trans_lt (mul_lt_of_lt_one_left hn h)
  let S := univ \ B
  have split (x : V) : degreeTo G S x + degreeTo G B x = G.degree x := by
    rw [← degreeTo_union G (show Disjoint S B from sdiff_disjoint),
      sdiff_union_of_subset (subset_univ B), degreeTo_univ]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [← card_pos, card_sdiff_of_subset (subset_univ B), card_univ]
    omega
  · have eq : S.card + B.card = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ B), card_univ]
      omega
    have eq' : (S.card : ℝ) + B.card = Fintype.card V := by exact_mod_cast eq
    linarith only [eq', loss]
  · intro x
    have good : (d : ℝ) - G.degree x.val ≤ r * d :=
      le_of_not_gt fun h => (mem_sdiff.mp x.property).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [← degreeTo_eq_induce]
    linarith only [split x.val, degreeTo_le_card G B x.val, good, loss,
      mul_le_mul_of_nonneg_right rr hd'.le]
  · intro x
    have h : (G.degree x.val : ℝ) ≤ d := by exact_mod_cast cap x.val
    have hu : degreeTo G S x.val ≤ d := by
      linarith only [degreeTo_nonneg G B x.val, split x.val, h]
    rw [degreeTo_eq_induce G S x] at hu
    exact_mod_cast hu

/-- Each copy has precisely one opposite-side neighbor for every original neighbor. -/
theorem double_degree (x : V ⊕ V) :
    G.bipartiteDoubleCover.degree x = G.degree (Sum.elim id id x) := by
  cases x with
  | inl v =>
    have eq : G.bipartiteDoubleCover.neighborFinset (.inl v) =
        (G.neighborFinset v).map (.inr : V ↪ V ⊕ V) := by
      ext y
      rw [mem_neighborFinset]
      cases y <;> simp [bipartiteDoubleCover]
    rw [← card_neighborFinset_eq_degree, eq, card_map, card_neighborFinset_eq_degree]
    rfl
  | inr v =>
    have eq : G.bipartiteDoubleCover.neighborFinset (.inr v) =
        (G.neighborFinset v).map (.inl : V ↪ V ⊕ V) := by
      ext y
      rw [mem_neighborFinset]
      cases y <;> simp [bipartiteDoubleCover]
    rw [← card_neighborFinset_eq_degree, eq, card_map, card_neighborFinset_eq_degree]
    rfl

/-- The cut partition obtained from the hypotheses on the original dense graph.
The numerical hypotheses on the scales are just those used before the mirror step. -/
theorem dense_double_partition [Nonempty V] (hd : 0 < d) (hl : 1 ≤ L) (hr : 0 < r)
    (small : L * r ≤ 1 / 40) (cap : ∀ x, G.degree x ≤ d)
    (order : (Fintype.card V : ℝ) ≤ L * d)
    (dense : (1 - r ^ 2) * d * Fintype.card V ≤ 2 * (G.edgeFinset.card : ℝ))
    {σ : ℕ → ℝ} {K : ℕ} (scales : CutScales σ K) (limit : 6 * L < K + 1) :
    ∃ S : Finset V, Trimmed G d L r S ∧
      ∃ (t : ℕ) (P : Finset (Finset (S ⊕ S))), 1 ≤ t ∧ t ≤ K ∧ P.card = t ∧
        Cells (G.induce (S : Set V)).bipartiteDoubleCover d (spent σ t * d ^ 2) P ∧
        ∀ X ∈ P, RobustCut (G.induce (S : Set V)).bipartiteDoubleCover d (σ t * d ^ 2) X := by
  obtain ⟨S, trim⟩ := trim_dense G hd hl hr small cap order dense
  let _ : Nonempty S := trim.nonempty.to_subtype
  let H := G.induce (S : Set V)
  have low (x : S ⊕ S) : 19 / 20 * (d : ℝ) ≤ H.bipartiteDoubleCover.degree x := by
    rw [double_degree]
    apply le_trans _ (trim.lower _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have size : 3 * (Fintype.card (S ⊕ S) : ℝ) < (K + 1 : ℝ) * d := by
    rw [Fintype.card_sum, Fintype.card_coe, Nat.cast_add]
    have capS : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
    linarith only [capS, order, mul_lt_mul_of_pos_right limit (show 0 < (d : ℝ) by positivity)]
  exact ⟨S, trim, cut_partition H.bipartiteDoubleCover hd low scales size⟩

end

end TotalColoring.Extraction
