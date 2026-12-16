import TotalColoring.Extraction

/-!
# Extraction of the first family with a degree upper bound

The underlying simple graph of a regular multigraph need not be regular.
These are the deficit, enlargement and packing arguments of
`TotalColoring.Extraction` in v66 with the upper bound as the sole degree
hypothesis. We keep its `FirstCore` and `FirstFamily` so their estimates
apply to the underlying graph without any change of definitions.
-/

namespace MultiTotal.First

open Finset SimpleGraph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} {r μ : ℝ}

theorem row_le (hG : ∀ x, G.degree x ≤ d) (S : Finset V) (x : V) :
    degreeTo G S x ≤ d := by
  have eq : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  apply (degreeTo_mono G (subset_univ S) x).trans
  rw [degreeTo, eq, card_neighborFinset_eq_degree]
  exact_mod_cast hG x

theorem rows_le (hG : ∀ x, G.degree x ≤ d) {S T : Finset V}
    (dis : Disjoint S T) (x : V) : degreeTo G S x + degreeTo G T x ≤ d := by
  rw [← degreeTo_union G dis]
  exact row_le G hG _ _

/-- Discard the vertices whose degree deficit exceeds `10rd`. -/
theorem dense_seed (hG : ∀ x, G.degree x ≤ d) (hd : 0 < d) (hr : 0 < r)
    (small : 10 * r ≤ 1) {U : Finset V} (size : U.card ≤ d)
    (dense : (1 - 50 * r ^ 2) * d * U.card < ∑ x ∈ U, degreeTo G U x) :
    ∃ S ⊆ U, S.Nonempty ∧ ∀ x ∈ S, (1 - 20 * r) * d ≤ degreeTo G S x := by
  let B := U.filter fun x => 10 * r * d < (d : ℝ) - degreeTo G U x
  have sub : B ⊆ U := filter_subset _ _
  have deficit : (B.card : ℝ) * (10 * r * d) < 50 * r ^ 2 * d * U.card := by
    calc
      _ = ∑ _x ∈ B, 10 * r * d := by simp
      _ ≤ ∑ x ∈ B, ((d : ℝ) - degreeTo G U x) :=
        sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
      _ ≤ ∑ x ∈ U, ((d : ℝ) - degreeTo G U x) :=
        sum_le_sum_of_subset_of_nonneg sub fun x _ _ => sub_nonneg.mpr (row_le G hG U x)
      _ < _ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        linarith
  have few : (B.card : ℝ) < 10 * r * U.card := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 10 * r * (d : ℝ) by positivity)
    linarith only [deficit, show 0 ≤ r ^ 2 * d * (U.card : ℝ) by positivity]
  have fewer : B.card < U.card := by
    have h := few.trans_le (mul_le_of_le_one_left (by positivity) small)
    exact_mod_cast h
  have loss : (B.card : ℝ) ≤ 10 * r * d :=
    few.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by positivity))
  refine ⟨U \ B, sdiff_subset, ?_, ?_⟩
  · rw [← card_pos, card_sdiff_of_subset sub]
    omega
  · intro x hx
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hx
    have good : (d : ℝ) - degreeTo G U x ≤ 10 * r * d :=
      le_of_not_gt fun h => hout (mem_filter.mpr ⟨hin, h⟩)
    have split := degreeTo_union G (show Disjoint (U \ B) B from sdiff_disjoint) x
    rw [sdiff_union_of_subset sub] at split
    linarith only [degreeTo_le_card G B x, split, good, loss]

/-- Enlarge a dense set by the vertices with many neighbors in it.
The last conclusion records which degree bound prevents overlap with existing cores. -/
theorem enlarge_seed (hG : ∀ x, G.degree x ≤ d) (hd : 0 < d)
    (hr : 0 < r) (scale : 160 * r ≤ μ) (small : μ ≤ 1 / 4)
    {S : Finset V} (ne : S.Nonempty) (size : S.card ≤ d)
    (dense : ∀ x ∈ S, (1 - 20 * r) * d ≤ degreeTo G S x) :
    ∃ T : Finset V, S ⊆ T ∧ FirstCore G d r μ T ∧
      ∀ x ∈ T, (1 - μ / 2) * d ≤ degreeTo G S x := by
  let A := univ.filter fun x => x ∉ S ∧ (1 - μ / 2) * d ≤ degreeTo G S x
  have dis : Disjoint S A := disjoint_left.mpr fun _ hx ha => (mem_filter.mp ha).2.1 hx
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have cap : (S.card : ℝ) ≤ d := by exact_mod_cast size
  have err : 20 * r * d ≤ μ / 2 * d := by
    exact mul_le_mul_of_nonneg_right (by linarith) hd'.le
  have old : (S.card : ℝ) * (20 * r * d) ≤ 20 * r * d ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right cap (show 0 ≤ 20 * r * d by positivity)]
  have charge : (A.card : ℝ) * ((1 - μ / 2) * d) ≤ 20 * r * d ^ 2 := by
    calc
      _ = ∑ _x ∈ A, (1 - μ / 2) * d := by simp
      _ ≤ ∑ x ∈ A, degreeTo G S x := sum_le_sum fun _ hx => (mem_filter.mp hx).2.2
      _ = ∑ x ∈ S, degreeTo G A x := sum_degreeTo_comm G A S
      _ ≤ ∑ _x ∈ S, 20 * r * d := sum_le_sum fun x hx => by
        linarith only [dense x hx, rows_le G hG dis x]
      _ ≤ _ := by simpa using old
  have few : (A.card : ℝ) ≤ 40 * r * d := by
    apply le_of_mul_le_mul_right _ hd'
    have low : (1 / 2 : ℝ) * d ≤ (1 - μ / 2) * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd'.le
    linarith only [charge, mul_le_mul_of_nonneg_left low (show 0 ≤ (A.card : ℝ) by positivity)]
  have contained : S ⊆ S ∪ A := subset_union_left
  have all (x : V) (hx : x ∈ S ∪ A) : (1 - μ / 2) * d ≤ degreeTo G S x := by
    rcases mem_union.mp hx with hx | hx
    · linarith only [dense x hx, err]
    · exact (mem_filter.mp hx).2.2
  refine ⟨S ∪ A, contained, ⟨ne.mono contained, ?_, ?_, ?_, ?_⟩, all⟩
  · obtain ⟨x, hx⟩ := ne
    rw [card_union_of_disjoint dis, Nat.cast_add, abs_le]
    constructor <;> linarith only [dense x hx, degreeTo_le_card G S x, cap, few,
      show 0 ≤ r * d by positivity, show 0 ≤ (A.card : ℝ) by positivity]
  · unfold boundary
    rw [sum_union dis]
    have sBound : ∑ x ∈ S, ((d : ℝ) - degreeTo G (S ∪ A) x) ≤ 20 * r * d ^ 2 := by
      calc
        _ ≤ ∑ _x ∈ S, 20 * r * d := sum_le_sum fun x hx => by
          linarith only [dense x hx, degreeTo_mono G contained x]
        _ ≤ _ := by simpa using old
    have aBound : ∑ x ∈ A, ((d : ℝ) - degreeTo G (S ∪ A) x) ≤ 40 * r * d ^ 2 := by
      calc
        _ ≤ ∑ _x ∈ A, (d : ℝ) :=
          sum_le_sum fun x _ => sub_le_self _ (degreeTo_nonneg G _ x)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          linarith only [mul_le_mul_of_nonneg_right few hd'.le]
    linarith only [sBound, aBound, show 0 ≤ r * d ^ 2 by positivity]
  · intro x hx
    have cmp : (1 - μ) * d ≤ (1 - μ / 2) * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd'.le
    exact cmp.trans ((all x hx).trans (degreeTo_mono G contained x))
  · intro x hx
    have outside : degreeTo G S x < (1 - μ / 2) * d := by
      apply lt_of_not_ge
      exact fun h => hx (mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, fun hs => hx (contained hs), h⟩))
    have top : 40 * r * d ≤ μ / 4 * d := mul_le_mul_of_nonneg_right (by linarith) hd'.le
    rw [degreeTo_union G dis]
    linarith only [degreeTo_le_card G A x, few, outside, top]

/-- Step 1 of the dense-core extraction, with explicit sufficient bounds on the parameters. -/
theorem first_family (hG : ∀ x, G.degree x ≤ d) (hd : 0 < d)
    (hr : 0 < r) (scale : 160 * r ≤ μ) (small : μ ≤ 1 / 4) :
    ∃ A : Finset (Finset V), FirstFamily G d r μ A := by
  let families := univ.filter fun A : Finset (Finset V) =>
    (A : Set (Finset V)).PairwiseDisjoint id ∧ ∀ S ∈ A, FirstCore G d r μ S
  have ne : families.Nonempty := ⟨∅, by simp [families]⟩
  obtain ⟨A, hA, maximal⟩ := exists_max_image families card ne
  obtain ⟨pair, cores⟩ := (mem_filter.mp hA).2
  refine ⟨A, pair, cores, ?_⟩
  intro U cap outside
  by_contra! contra
  obtain ⟨S, sub, hS, dense⟩ := dense_seed G hG hd hr (by linarith) cap contra
  obtain ⟨T, _, core, contact⟩ :=
    enlarge_seed G hG hd hr scale small hS ((card_le_card sub).trans cap) dense
  have dis (R : Finset V) (hR : R ∈ A) : Disjoint T R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have low := (cores R hR).inside x hy
    have high := contact x hx
    have total := rows_le G hG ((outside R hR).mono_left sub) x
    have room : (0 : ℝ) < (1 - 3 * μ / 2) * d :=
      mul_pos (by linarith) (by exact_mod_cast hd)
    linarith only [low, high, total, room]
  have fresh : T ∉ A := by
    intro ht
    obtain ⟨x, hx⟩ := core.nonempty
    exact disjoint_left.mp (dis T ht) hx hx
  have more : insert T A ∈ families := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨pair, fun R hR _ => dis R hR⟩
    · intro R hR
      rcases mem_insert.mp hR with rfl | old
      · exact core
      · exact cores R old
  have larger := maximal _ more
  rw [card_insert_of_notMem fresh] at larger
  omega

end
end MultiTotal.First
