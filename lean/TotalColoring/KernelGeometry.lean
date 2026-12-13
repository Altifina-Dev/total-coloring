import TotalColoring.StagesPreparedLoad
import TotalColoring.BalanceEarly
import TotalColoring.KernelMatch
import TotalColoring.KernelJump

/-! Side sizes and numbers of free vertices in paired cores.
The same estimates apply to the two orientations of each pair. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L η : ℝ} {d : ℕ}

def width (i : I) := max ((P.part i).card : ℝ) (P.part (P.opposite i)).card

structure PairSizes (d : ℕ) (η : ℝ) : Prop where
  low : ∀ i, P.opposite i ≠ i → 99/100*(d:ℝ) ≤ (P.part i).card
  load : ∀ i, P.opposite i ≠ i → (P.load G i : ℝ) ≤ η * d ^ 2
  small : η ≤ 1/100
  scale : 2 ≤ η * d

variable {P G} (h : P.PairSizes G d η)

include h

omit [DecidableRel G.Adj] in
theorem PairSizes.width_low (i : I) (hi : P.opposite i ≠ i) :
    (d:ℝ)/2 ≤ P.width i :=
  le_trans (by linarith only [h.low i hi, Nat.cast_nonneg (α := ℝ) d]) (le_max_left _ _)

theorem PairSizes.width_high (reg : G.IsRegularOfDegree d) (i : I) (hi : P.opposite i ≠ i) :
    P.width i ≤ (P.part i).card + η * d := by
  have pos := pos_of_mul_pos_right (show 0 < η * d by linarith only [h.scale])
    (pos_of_mul_pos_left (show 0 < η * d by linarith only [h.scale]) (Nat.cast_nonneg d)).le
  apply max_le (by linarith only [h.scale])
  apply le_of_mul_le_mul_left _ pos
  linarith only [P.load_difference G reg i, h.load (P.opposite i) (P.inv.injective.ne hi),
    Nat.cast_nonneg (α := ℝ) (P.load G i)]

theorem PairSizes.width_bound (reg : G.IsRegularOfDegree d) (i : I) (hi : P.opposite i ≠ i) :
    0.9 * P.width i ≤ (P.part i).card ∧
    0.9 * P.width i ≤ (P.part (P.opposite i)).card := by
  have one (j : I) (hj : P.opposite j ≠ j) : 0.9 * P.width j ≤ (P.part j).card := by
    linarith only [h.width_high reg j hj, h.low j hj,
      mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg d), Nat.cast_nonneg (α := ℝ) d]
  refine ⟨one i hi, ?_⟩
  have right := one (P.opposite i) (P.inv.injective.ne hi)
  rwa [width, P.inv, max_comm] at right

variable [Fintype I] {r : ℕ} {R : P.Rows G L d}
    {F : SimpleGraph (P.Vertex G L d)} {B : Oriented.System.Classes F (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ} {γ s : ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)

include early half

theorem PairSizes.occupied (c : Fin r) (i : I) (hi : P.opposite i ≠ i) :
    B.count c (P.originalPart G L d i) ≤ 3 * η * d := by
  have pos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from Nat.zero_lt_of_lt c.isLt)
  have le : (d:ℝ) ≤ 2 * r := by exact_mod_cast half
  have bound : (P.load G i : ℝ) / r ≤ 2 * η * d := by
    rw [div_le_iff₀ pos]
    linarith only [h.load i hi,
      mul_le_mul_of_nonneg_left le (show 0 ≤ η * d by linarith only [h.scale])]
  linarith only [early.paired i hi c, bound, h.scale]

theorem PairSizes.free (reg : G.IsRegularOfDegree d) (c : Fin r)
    (i : I) (hi : P.opposite i ≠ i) :
    P.width i / 2 ≤ P.freeCount G B c i := by
  have eq : B.count c (P.originalPart G L d i) =
      ((P.part i).card : ℝ) - P.freeCount G B c i := by
    rw [Oriented.System.Classes.count_eq, originalPart, card_map]
    rfl
  linarith only [h.width_high reg i hi, h.occupied early half c i hi, eq, h.low i hi,
    mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg d), Nat.cast_nonneg (α := ℝ) d]

end
end TotalColoring.Host.Parts
