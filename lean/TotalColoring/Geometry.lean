import TotalColoring.Additions
import TotalColoring.ExtractionThresholds
import TotalColoring.VertexStage

/-! Composition of the two-scale extraction with the coloring reduction.
Choose the type cap and density deficit before the graph. The exterior
and replacement gaps refer to the sets after adding vertices. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d K J : ℕ} {a : CoreAllowances} {L w r ε : ℝ} {α σ : ℕ → ℝ}
    {A P : Finset (Finset V)}

/-- Constants used when the first cores have already been chosen. -/
structure Scales (L ε : ℝ) (α σ : ℕ → ℝ) (K J : ℕ) (r : ℝ) : Prop where
  hierarchy : Hierarchy L σ K
  positive : 0 < ε
  start : 0 < r
  tiny : L * r ≤ 1 / 40
  calibrated : ∀ i, 1 ≤ i → i ≤ K → Calibrated L ε α σ r i J

theorem choose_scales (hl : 1 ≤ L) (εpos : 0 < ε)
    (positive : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r := by
  obtain ⟨K, J, σ, r, hr, hier, bounded⟩ := finite_type_scales hl εpos positive
  obtain ⟨small, stages⟩ := bounded r hr le_rfl
  exact ⟨K, J, σ, r, hier, εpos, hr, small, stages⟩

namespace Scales

variable (s : Scales L ε α σ K J r)

include s

theorem error_small (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ K) :
    errorAt L r σ i < ε := by
  have cmp := (s.calibrated i hi hk).accuracy
  have le : 0 ≤ errorAt L r σ i := by
    have hl := s.hierarchy.scale
    have lp : 0 < L := by linarith
    have hr := s.start
    unfold errorAt lossAt
    positivity
  linarith only [s.positive, cmp, mul_le_mul_of_nonneg_right s.hierarchy.scale le]

theorem extend_first (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    (first : FirstFamily G d w a.μ A) :
    ∃ P, TwoScales G d a.μ w L r σ K A P := by
  obtain ⟨P, maximal⟩ := exists_maximum (StageCore G d L r σ K) (univ \ covered A)
  have incl (U : Finset V) (out : Disjoint U (covered A)) : U ⊆ univ \ covered A :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp out hx⟩
  refine ⟨P, first, maximal, ?_, ?_, ?_⟩
  · intro U cap out
    apply first.edge_bound G cap
    exact fun W hw => out.mono_right (fun x hx => mem_covered.mpr ⟨W, hw, hx⟩)
  · intro U cap out away
    rw [← sum_degreeTo_self]
    exact exterior_gap G reg hd s.start s.tiny s.hierarchy maximal (incl U out) cap away
  · intro U cap out whole gain
    rw [← sum_degreeTo_self]
    exact replacement_gap G reg hd s.start s.tiny s.hierarchy maximal (incl U out) cap whole gain

/-- Any collection of whole enlarged cores is allowed, so this applies
in particular to the bipartite cores required in the jump-cut proof. -/
theorem augmented_gap (hd : 0 < d) {μ : ℝ} (pack : TwoScales G d μ w L r σ K A P)
    (parts : Finset V → Finset (Finset V)) {U X : Finset V} {Q : Finset (Finset V)}
    (select : Q ⊆ P) (out : X ⊆ exteriorSet G d μ A P parts)
    (eq : U = X ∪ Q.biUnion (enlarged G d μ A P parts))
    (size : (U.card : ℝ) ≤ L * d) (gain : ε * d ≤ (X.card : ℝ)) :
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - r ^ 2) * d * U.card := by
  apply TwoScales.whole_after G pack parts select out eq size
  exact fun i hi hk => (mul_lt_mul_of_pos_right (s.error_small i hi hk)
    (show (0 : ℝ) < d by exact_mod_cast hd)).trans_le gain

end Scales

/-- Uniform input from the host and coloring construction after extraction.
All later numerical thresholds may depend on the scales, but none may
depend on the graph or its order. -/
def ColoringAfterPacking : Prop :=
  ∃ (a : CoreAllowances) (w L ε : ℝ) (α : ℕ → ℝ),
    0 < w ∧ 160 * w ≤ a.μ ∧ 1 ≤ L ∧ 0 < ε ∧ (∀ j, 3 ≤ j → 0 < α j) ∧
    ∀ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r →
      ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
        ∀ A P, TwoScales G d a.μ w L r σ K A P → Nonempty (VertexStage G d a w L J A)

theorem vertices_of_packing (make : ColoringAfterPacking) : VertexConstruction := by
  obtain ⟨a, w, L, ε, α, hw, scale, hl, hε, pos, make⟩ := make
  obtain ⟨K, J, σ, r, scales⟩ := choose_scales hl hε pos
  obtain ⟨D, build⟩ := make K J σ r scales
  refine ⟨a, w, L, J, max D 1, hw, scale, ?_⟩
  intro d V _ G _ large sparse conn reg A first
  obtain ⟨threshold, hd⟩ := max_le_iff.mp large
  obtain ⟨P, packing⟩ := scales.extend_first (a := a) hd reg first
  exact build d V G threshold sparse conn reg A P packing

theorem bound_of_packing (make : ColoringAfterPacking) : LargeDegreeBound :=
  bound_of_vertices (vertices_of_packing make)

end TotalColoring.Extraction
