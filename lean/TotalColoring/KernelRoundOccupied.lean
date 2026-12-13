import TotalColoring.KernelGeometry
import TotalColoring.KernelDormant

/-! Section 7. After rounding, each paired part meeting the physical set
lies entirely inside it. The occupied fraction of each such part is at
most six times the boundary parameter. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {L η γ s : ℝ} {d r : ℕ} [DecidableEq (P.Vertex G L d)]
    {R : P.Rows G L d} {F : SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes F (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}

theorem PairSizes.round_occupied (h : P.PairSizes G d η) (early : P.Early G R B w γ s)
    (half : d ≤ 2*r) (c : Fin r) {N₀ : ℝ} (U : Finset (P.Vertex G L d))
    (physical : ∀ x ∈ U, ¬ P.aux G L d x)
    (whole : ∀ i, P.opposite i ≠ i →
      P.originalCore G L d i ⊆ U ∨ Disjoint (P.originalCore G L d i) U)
    (size : (U.card : ℝ) ≤ 2 * N₀ * d) :
    B.count c (U \ P.liveZone G L d) ≤ 12 * N₀ * η * d := by
  let A := univ.filter fun i => P.opposite i ≠ i ∧ P.originalPart G L d i ⊆ U
  let used (i : I) := (P.originalPart G L d i).filter fun x => ¬ B.free c x
  have cover : ((U \ P.liveZone G L d).filter fun x => ¬ B.free c x) ⊆ A.biUnion used := by
    intro x hx
    obtain ⟨hit, busy⟩ := mem_filter.mp hx
    obtain ⟨inside, out⟩ := mem_sdiff.mp hit
    obtain ⟨i, ne, hi⟩ := (P.active_cases G L d (physical x inside)).resolve_left out
    have all := (whole i ne).resolve_right fun dis =>
      disjoint_left.mp dis (mem_union_left _ hi) inside
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ne, subset_union_left.trans all⟩,
      mem_filter.mpr ⟨hi, busy⟩⟩
  have dis : (↑A : Set I).PairwiseDisjoint (P.originalPart G L d) :=
    fun i _ j _ ne => P.originalPart_disjoint G L d i j ne
  have sub : A.biUnion (P.originalPart G L d) ⊆ U := by
    intro x hx
    obtain ⟨i, hi, hit⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2.2 hit
  have total : (∑ i ∈ A, ((P.originalPart G L d i).card : ℝ)) ≤ 2 * N₀ * d := by
    rw [← Nat.cast_sum, ← card_biUnion dis]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans size
  have ep := pos_of_mul_pos_left (show 0 < η * d by linarith only [h.scale]) (Nat.cast_nonneg d)
  refine le_trans (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ A, 6 * η * (P.originalPart G L d i).card := by
      apply sum_le_sum
      intro i hi
      have ne := (mem_filter.mp hi).2.1
      refine (h.occupied early half c i ne).trans ?_
      rw [originalPart, card_map]
      have low : (d : ℝ) ≤ 2 * (P.part i).card := by
        linarith only [h.low i ne, Nat.cast_nonneg (α := ℝ) d]
      linarith only [mul_le_mul_of_nonneg_left low ep.le]
    _ = 6 * η * ∑ i ∈ A, ((P.originalPart G L d i).card : ℝ) := by rw [mul_sum]
    _ ≤ 6 * η * (2 * N₀ * d) := mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by ring

end TotalColoring.Host.Parts
