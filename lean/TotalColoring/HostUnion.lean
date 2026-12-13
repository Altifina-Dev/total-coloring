import TotalColoring.HostJoin

/-!
# Density bound for the union of the two edge sets

Charge nonvirtual edges touching a replacement graph at most twice
to their ends in the replacement graphs. Only the subgraph on the
remaining vertices needs the exterior gap.
-/

namespace TotalColoring.Host

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {W : Type} (B J : SimpleGraph W) [DecidableRel B.Adj] [DecidableRel J.Adj]

theorem sup_degreeTo (dis : Disjoint B J) (U : Finset W) (x : W) :
    degreeTo (B ⊔ J) U x = degreeTo B U x + degreeTo J U x := by
  have eq : U.filter ((B ⊔ J).Adj x) = U.filter (B.Adj x) ∪ U.filter (J.Adj x) := by
    ext y
    simp [sup_adj, and_or_left]
  have sep : Disjoint (U.filter (B.Adj x)) (U.filter (J.Adj x)) := by
    apply Finset.disjoint_left.mpr
    intro y hb hj
    exact SimpleGraph.disjoint_left.mp dis x y (mem_filter.mp hb).2 (mem_filter.mp hj).2
  simp only [degreeTo, eq, card_union_of_disjoint sep, Nat.cast_add]

variable [Fintype W]

theorem sup_degree (dis : Disjoint B J) (x : W) :
    (B ⊔ J).degree x = B.degree x + J.degree x := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint x dis, card_disjUnion,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

theorem degreeTo_cap (U : Finset W) (x : W) : degreeTo B U x ≤ B.degree x := by
  have sub : U.filter (B.Adj x) ⊆ B.neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset]
    exact (mem_filter.mp hy).2
  rw [← card_neighborFinset_eq_degree, degreeTo]
  exact_mod_cast card_le_card sub

theorem charge {U R : Finset W} (sub : R ⊆ U) {c : ℝ} (bounds : ∀ x ∈ R, (B.degree x : ℝ) ≤ c) :
    ∑ x ∈ U, degreeTo B U x ≤
      (∑ x ∈ U \ R, degreeTo B (U \ R) x) + 2 * c * R.card := by
  let T := U \ R
  have dis : Disjoint T R := sdiff_disjoint
  have eq : T ∪ R = U := sdiff_union_of_subset sub
  have cap (S : Finset W) : ∑ x ∈ R, degreeTo B S x ≤ c * R.card := by
    refine le_trans (sum_le_sum (g := fun _ => c) fun x hx =>
      (degreeTo_cap B S x).trans (bounds x hx)) ?_
    simp [mul_comm]
  have split : ∑ x ∈ U, degreeTo B U x = (∑ x ∈ T, degreeTo B T x) +
      (∑ x ∈ R, degreeTo B T x) + ∑ x ∈ R, degreeTo B U x := by
    have row (x : W) : degreeTo B U x = degreeTo B T x + degreeTo B R x :=
      by rw [← degreeTo_union B dis, eq]
    rw [← sum_degreeTo_comm B T R, ← sum_add_distrib]
    have splitU := sum_union dis (f := degreeTo B U)
    rw [eq] at splitU
    rw [splitU]
    congr 1
    exact sum_congr rfl fun x _ => row x
  rw [split]
  change _ ≤ (∑ x ∈ T, degreeTo B T x) + _
  linarith only [cap T, cap U]

theorem host_gap {L β : ℝ} {d : ℕ} (r : Ready L d) (dis : Disjoint B J)
    {U R : Finset W} (sub : R ⊆ U)
    (bounds : ∀ x ∈ R, (B.degree x : ℝ) ≤ d / 10000 + 1)
    (virt : ∑ x ∈ U, degreeTo J U x ≤ 1 / 20 * d * R.card)
    (gap : ∑ x ∈ U \ R, degreeTo B (U \ R) x ≤ (1 - β) * d * (U \ R).card) :
    2 * ((((B ⊔ J).induce (U : Set W)).edgeFinset.card) : ℝ) ≤
      (1 - min β (9 / 10)) * d * U.card := by
  have size : (U.card : ℝ) = ((U \ R).card : ℝ) + R.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card sub).symm
  have vr : 2 * ((d : ℝ) / 10000 + 1) + 1 / 20 * d ≤ (1 - min β (9 / 10)) * d := by
    linarith only [r.degree, mul_le_mul_of_nonneg_right (min_le_right β (9 / 10))
      (show 0 ≤ (d : ℝ) by positivity)]
  have out := mul_le_mul_of_nonneg_right (min_le_left β (9 / 10))
    (show 0 ≤ (d : ℝ) * (U \ R).card by positivity)
  rw [← sum_degreeTo_self, size]
  simp_rw [sup_degreeTo B J dis]
  rw [sum_add_distrib]
  linarith only [out, gap, virt, charge B sub bounds,
    mul_le_mul_of_nonneg_right vr (show 0 ≤ (R.card : ℝ) by positivity)]

theorem assembled_gap {I : Type} [Fintype I] {A : I → Type} (E : ∀ i, A i ↪ W)
    {L β : ℝ} {d : ℕ} (r : Ready L d) (dis : Disjoint B J)
    {U : Finset W} (bounds : ∀ i x, (B.degree (E i x) : ℝ) ≤ d / 10000 + 1)
    (virt : ∑ x ∈ U, degreeTo J U x ≤ 1 / 20 * d * (inner E U).card)
    (gap : ∀ T ⊆ U, (∀ v ∈ T, ∀ i x, E i x ≠ v) →
      ∑ x ∈ T, degreeTo B T x ≤ (1 - β) * d * T.card) :
    2 * ((((B ⊔ J).induce (U : Set W)).edgeFinset.card) : ℝ) ≤
      (1 - min β (9 / 10)) * d * U.card := by
  refine host_gap B J r dis (inner_subset E U) ?_ virt (gap _ sdiff_subset ?_)
  · intro v hv
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hi
    exact bounds i x
  · exact fun _ hv => away E hv

end

end TotalColoring.Host
