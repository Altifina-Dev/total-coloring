import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first family of dense cores in Section 4

Take `r` with `β = r²`. A set of order at most `d` above the exterior
density bound contains a nonempty set of minimum internal degree at least
`(1 - 20r)d`. Adding every vertex with at least `(1 - μ/2)d` neighbors
in this set gives one ordinary core.

We maximize the number of disjoint cores satisfying the final estimates.
The enlargement of a new set disjoint from all existing cores cannot enter
any of them, because their vertices already have many internal neighbors.
This allows enlargement before the maximality argument.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbors of `x` belonging to `S`. -/
def degreeTo (S : Finset V) (x : V) : ℝ := (S.filter (G.Adj x)).card

theorem degreeTo_nonneg (S : Finset V) (x : V) : 0 ≤ degreeTo G S x := by
  unfold degreeTo
  positivity

theorem degreeTo_le_card (S : Finset V) (x : V) : degreeTo G S x ≤ S.card := by
  unfold degreeTo
  exact_mod_cast card_filter_le S (G.Adj x)

theorem degreeTo_mono {S T : Finset V} (h : S ⊆ T) (x : V) :
    degreeTo G S x ≤ degreeTo G T x := by
  unfold degreeTo
  exact_mod_cast card_le_card (filter_subset_filter (G.Adj x) h)

theorem degreeTo_union {S T : Finset V} (h : Disjoint S T) (x : V) :
    degreeTo G (S ∪ T) x = degreeTo G S x + degreeTo G T x := by
  unfold degreeTo
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]

/-- The two sums count the same ordered incidences in opposite directions. -/
theorem sum_degreeTo_comm (S T : Finset V) :
    ∑ x ∈ S, degreeTo G T x = ∑ y ∈ T, degreeTo G S y := by
  have row (x : V) (U : Finset V) :
      degreeTo G U x = ∑ y ∈ U, if G.Adj x y then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [degreeTo]
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj y x from fun a => h a.symm]

section Induced

theorem degreeTo_eq_induce (S : Finset V) (x : S) :
    degreeTo G S x.val = (G.induce (S : Set V)).degree x := by
  have hm : ((G.induce (S : Set V)).neighborFinset x).map
      (.subtype fun z => z ∈ (S : Set V)) = S.filter (G.Adj x.val) := by
    ext z
    simp [and_comm]
  have hc := congrArg Finset.card hm
  rw [card_map, card_neighborFinset_eq_degree] at hc
  unfold degreeTo
  exact_mod_cast hc.symm

/-- Twice the edge count in the induced graph, in the notation of the density bound. -/
theorem sum_degreeTo_self (S : Finset V) :
    ∑ x ∈ S, degreeTo G S x = 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
  rw [sum_subtype (p := fun z => z ∈ (S : Set V)) (F := inferInstanceAs (Fintype (S : Set V)))
    S (fun _ => Iff.rfl) (degreeTo G S)]
  simp_rw [degreeTo_eq_induce]
  exact_mod_cast (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges

end Induced

variable [Fintype V] {d : ℕ}

theorem degreeTo_le (hG : G.IsRegularOfDegree d) (S : Finset V) (x : V) :
    degreeTo G S x ≤ d := by
  have hu : degreeTo G univ x = d := by
    have eq : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
    rw [degreeTo, eq, card_neighborFinset_eq_degree, hG x]
  exact (degreeTo_mono G (subset_univ S) x).trans_eq hu

theorem degreeTo_add_le (hG : G.IsRegularOfDegree d) {S T : Finset V}
    (h : Disjoint S T) (x : V) : degreeTo G S x + degreeTo G T x ≤ d := by
  rw [← degreeTo_union G h]
  exact degreeTo_le G hG _ _

/-- The sum of boundary degrees, before division by the square of the degree. -/
def boundary (d : ℕ) (S : Finset V) : ℝ := ∑ x ∈ S, ((d : ℝ) - degreeTo G S x)

/-- An exterior contact with an ordinary core uses one boundary incidence. -/
theorem sum_contacts_le_boundary (hG : G.IsRegularOfDegree d) {S U : Finset V}
    (dis : Disjoint U S) : ∑ x ∈ U, degreeTo G S x ≤ boundary G d S := by
  rw [sum_degreeTo_comm, boundary]
  exact sum_le_sum fun x _ => le_sub_iff_add_le.mpr (degreeTo_add_le G hG dis x)

/-- A tight ordinary core satisfying the first-family estimates. -/
structure FirstCore (d : ℕ) (r μ : ℝ) (S : Finset V) : Prop where
  nonempty : S.Nonempty
  size : |(S.card : ℝ) - d| ≤ 100 * r * d
  cut : boundary G d S ≤ 100 * r * d ^ 2
  inside : ∀ x ∈ S, (1 - μ) * d ≤ degreeTo G S x
  outside : ∀ x ∉ S, degreeTo G S x ≤ (1 - μ / 4) * d

variable {r μ : ℝ}

/-- Discard the vertices whose degree deficit exceeds `10rd`. -/
theorem dense_subset (hG : G.IsRegularOfDegree d) (hd : 0 < d) (hr : 0 < r)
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
        sum_le_sum_of_subset_of_nonneg sub fun x _ _ => sub_nonneg.mpr (degreeTo_le G hG U x)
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
theorem enlarge (hG : G.IsRegularOfDegree d) (hd : 0 < d)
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
        linarith only [dense x hx, degreeTo_add_le G hG dis x]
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

/-- The first family and the density bound inherited by all subsequent exterior sets. -/
structure FirstFamily (d : ℕ) (r μ : ℝ) (A : Finset (Finset V)) : Prop where
  disjoint : (A : Set (Finset V)).PairwiseDisjoint id
  core : ∀ S ∈ A, FirstCore G d r μ S
  exterior : ∀ U : Finset V, U.card ≤ d → (∀ S ∈ A, Disjoint U S) →
    ∑ x ∈ U, degreeTo G U x ≤ (1 - 50 * r ^ 2) * d * U.card

/-- Step 1 of the dense-core extraction, with explicit sufficient bounds on the parameters. -/
theorem first_family (hG : G.IsRegularOfDegree d) (hd : 0 < d)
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
  obtain ⟨S, sub, hS, dense⟩ := dense_subset G hG hd hr (by linarith) cap contra
  obtain ⟨T, _, core, contact⟩ :=
    enlarge G hG hd hr scale small hS ((card_le_card sub).trans cap) dense
  have dis (R : Finset V) (hR : R ∈ A) : Disjoint T R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have low := (cores R hR).inside x hy
    have high := contact x hx
    have total := degreeTo_add_le G hG ((outside R hR).mono_left sub) x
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

omit [Fintype V] in
/-- The density conclusion in terms of actual edges of the induced graph. -/
theorem FirstFamily.edge_bound {A : Finset (Finset V)}
    (family : FirstFamily G d r μ A) {U : Finset V} (cap : U.card ≤ d)
    (outside : ∀ S ∈ A, Disjoint U S) :
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - 50 * r ^ 2) * d * U.card := by
  rw [← sum_degreeTo_self]
  exact family.exterior U cap outside

end

end TotalColoring.Extraction
