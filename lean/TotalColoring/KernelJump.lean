import TotalColoring.KernelJumpExit

/-! Section 7. The jump loads on a paired core have the same size
correction as the boundary loads. The remaining discrepancy comes
from the error in the label split and the jump normalization. -/

namespace TotalColoring.Host.Parts

open Finset Reserve
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L γ η : ℝ} {d N j : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

omit [Fintype I] in
theorem load_difference (reg : G.IsRegularOfDegree d) (i : I) :
    (P.load G i : ℝ) - P.load G (P.opposite i) =
      d * ((P.part i).card - ((P.part (P.opposite i)).card : ℝ)) := by
  have one := P.load_eq G reg i
  have two := P.load_eq G reg (P.opposite i)
  rw [P.inv, ← Extraction.sum_degreeTo_comm] at two
  linarith only [one, two]

variable (jump : Jump (P.host G R) Q (P.lab G R) d N j)
    (share_eq : share j = γ / 4) (big : 80 ≤ γ * d)

include jump share_eq big

theorem jump_total (bounds : P.Bounds G d L) (en : 0 ≤ η) (room : 40 * (L + 2) ≤ η * (γ * d))
    (i : I) (paired : P.opposite i ≠ i) (load : (P.load G i : ℝ) ≤ η * d ^ 2) :
    P.jumpMass G Q i ≤ 2 * η * d := by
  by_cases hit : (P.part i).Nonempty
  · obtain ⟨x, _⟩ := hit
    have low := (P.jump_bounds G R Q jump share_eq big (.inl x)).2.1
    have pos : (0 : ℝ) < Q.maxDegree := by linarith only [low, big]
    have gp := pos_of_mul_pos_left (by linarith only [big] : 0 < γ * d) (Nat.cast_nonneg d)
    have err := (abs_le.mp (P.jump_mass_error G R Q jump share_eq big i paired)).2
    have dn := Nat.cast_nonneg (α := ℝ) d
    apply le_of_mul_le_mul_left _ pos
    linarith only [err, bounds.size i, mul_le_mul_of_nonneg_left load gp.le,
      mul_le_mul_of_nonneg_right room dn, mul_le_mul_of_nonneg_right low (mul_nonneg en dn),
      mul_nonneg (mul_nonneg en gp.le) (sq_nonneg (d : ℝ))]
  · rw [jumpMass, originalPart, not_nonempty_iff_eq_empty.mp hit, map_empty, sum_empty]
    positivity

theorem jump_difference (reg : G.IsRegularOfDegree d) (bounds : P.Bounds G d L)
    (en : 0 ≤ η) (small : 20 * η ≤ L + 2)
    (i : I) (paired : P.opposite i ≠ i) (load : (P.load G i : ℝ) ≤ η * d ^ 2)
    (opp : (P.load G (P.opposite i) : ℝ) ≤ η * d ^ 2) :
    |P.jumpMass G Q i - P.jumpMass G Q (P.opposite i) -
      ((P.part i).card - ((P.part (P.opposite i)).card : ℝ))| ≤ 51 * (L + 2) / γ := by
  have wide : 0 < γ * d := by linarith only [big]
  have gp := pos_of_mul_pos_left wide (Nat.cast_nonneg d)
  have dp := pos_of_mul_pos_right wide gp.le
  have lp : 0 ≤ L + 2 := by linarith only [en, small]
  by_cases live : Nonempty V
  case neg =>
    have empty (k : I) : P.part k = ∅ := eq_empty_of_forall_notMem fun x _ => live ⟨x⟩
    simp only [jumpMass, originalPart, empty, map_empty, sum_empty, card_empty, Nat.cast_zero,
      sub_zero, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) lp) gp.le
  obtain ⟨x⟩ := live
  obtain ⟨lower, low, high⟩ := P.jump_bounds G R Q jump share_eq big (.inl x)
  have pos : (0 : ℝ) < Q.maxDegree := by linarith only [low, big]
  let Δ := (P.part i).card - ((P.part (P.opposite i)).card : ℝ)
  have diff : (P.load G i : ℝ) - P.load G (P.opposite i) = d * Δ :=
    P.load_difference G reg i
  have gap : |Δ| ≤ η * d := by
    apply le_of_mul_le_mul_left _ dp
    rw [← abs_of_pos dp, ← abs_mul, abs_of_pos dp, ← diff, abs_le]
    constructor <;> linarith only [load, opp, Nat.cast_nonneg (α := ℝ) (P.load G i),
      Nat.cast_nonneg (α := ℝ) (P.load G (P.opposite i))]
  have correction : |(γ * d / 4 - Q.maxDegree) * Δ| ≤ 4 * (η * d) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr high)]
    exact mul_le_mul (by linarith only [lower]) gap (abs_nonneg _) (by norm_num)
  have room : 10 * (L + 2) * d + 4 * (η * d) ≤ (Q.maxDegree : ℝ) * (51 * (L + 2) / γ) := by
    rw [← mul_div_assoc, le_div_iff₀ gp]
    linarith only [mul_le_mul_of_nonneg_right low lp, mul_le_mul_of_nonneg_right small wide.le]
  have first := abs_le.mp (P.jump_mass_error G R Q jump share_eq big i paired)
  have second := abs_le.mp (P.jump_mass_error G R Q jump share_eq big (P.opposite i)
    (P.inv.injective.ne paired))
  have adjust := abs_le.mp correction
  have shift := congrArg (fun z : ℝ => γ / 4 * z) diff
  change |P.jumpMass G Q i - P.jumpMass G Q (P.opposite i) - Δ| ≤ _
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, abs_le]
  constructor <;> linarith only [first.1, first.2, second.1, second.2,
    adjust.1, adjust.2, shift, bounds.size i, bounds.size (P.opposite i), room]

end
end TotalColoring.Host.Parts
