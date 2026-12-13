import TotalColoring.KernelSystem
import TotalColoring.Zones

/-! The two parts of a paired core together have small jump mass.
This estimate is independent of the number of vertices in the core. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η : ℝ} {d N j : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)

include h

theorem zone_cut (i : I) (hi : P.opposite i ≠ i) :
    ∑ y ∈ P.originalCore G L d i, ∑ v, P.jumpMatrix G Q y v ≤ 4 * η * d := by
  have part (a : I) (ha : P.opposite a ≠ a) :=
    P.jump_total G R Q h.jump h.share_eq h.eighty h.bounds h.eta_pos.le h.room a ha
      (h.sizes.load a ha)
  rw [originalCore, sum_union (P.paired_disjoint G L d i hi)]
  exact (add_le_add (part i hi) (part _ (P.inv.injective.ne hi))).trans_eq (by ring)

theorem zone_dimensions (i : I) (hi : P.opposite i ≠ i) :
    ((P.originalCore G L d i).card : ℝ) ≤ 2 * P.width i ∧ (99:ℝ) / 100 * d ≤ P.width i := by
  refine ⟨?_, (h.sizes.low i hi).trans (le_max_left _ _)⟩
  rw [originalCore, card_union_of_disjoint (P.paired_disjoint G L d i hi), Nat.cast_add]
  simp only [originalPart, card_map, width, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem zone_size (i : I) (hi : P.opposite i ≠ i) :
    ((P.originalCore G L d i).card : ℝ) ≤ 2 * P.width i :=
  (h.zone_dimensions i hi).1

theorem zone_slots (i : I) (hi : P.opposite i ≠ i) :
    (P.originalCore G L d i).card ≤ ⌈P.width i / d⌉₊ * (2 * d) := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr h.ready.pos
  have ceil := (div_le_iff₀ dp).mp (Nat.le_ceil (P.width i / d))
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [h.zone_size i hi, ceil]

theorem zone_scale {t : ℝ} (low : 5 * η ≤ t) (i : I) (hi : P.opposite i ≠ i) :
    4 * η * d ≤ t * P.width i := by
  have val := (h.zone_dimensions i hi).2
  have tp : 0 ≤ t := by linarith only [h.eta_pos, low]
  linarith only [mul_le_mul_of_nonneg_left val tp,
    mul_le_mul_of_nonneg_right low (Nat.cast_nonneg d),
    mul_nonneg h.eta_pos.le (Nat.cast_nonneg d)]

end TotalColoring.Host.Parts.WalkInput
