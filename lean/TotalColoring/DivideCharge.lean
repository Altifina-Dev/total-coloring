import TotalColoring.DivideNumbers
import TotalColoring.DivideSumBlocks

/-! A sign can occur in two elements of the same block.
Counting their tests separately gives an upper bound at every scale. -/

namespace TotalColoring.Divide

open Finset
open scoped Classical
noncomputable section

variable {I X B : Type} [Fintype I] [Fintype X] [DecidableEq B]
    (w : I → X → ℝ) (v : X → B) {s : ℝ}

private theorem sign_count (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2)
    (inc : ∀ x j, ((univ.filter fun i => x ∈ block (w i) j).card : ℝ) ≤
      100 * s ^ 4 * (2 : ℝ) ^ (4 * j)) (b : B) (j : ℕ) :
    ((univ.filter fun i => b ∈ (block (w i) j).image v).card : ℝ) ≤
      200 * s ^ 4 * (2 : ℝ) ^ (4 * j) := by
  let U := univ.filter fun x => v x = b
  let tests (x : X) := univ.filter fun i => x ∈ block (w i) j
  have sub : (univ.filter fun i => b ∈ (block (w i) j).image v) ⊆ U.biUnion tests := by
    intro i hi
    obtain ⟨x, hx, eq⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, eq⟩, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have size : (U.card : ℝ) ≤ 2 := by exact_mod_cast two b
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (s := U) (fun x _ => inc x j)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ 2 * (100 * s ^ 4 * (2 : ℝ) ^ (4 * j)) :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by ring

theorem sign_charge (hs : 85 ≤ s) (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2)
    (inc : ∀ x j, ((univ.filter fun i => x ∈ block (w i) j).card : ℝ) ≤
      100 * s ^ 4 * (2 : ℝ) ^ (4 * j)) (n : ℕ) (b : B) :
    ∑ p ∈ (univ ×ˢ range n).filter (fun p : I × ℕ => b ∈ (block (w p.1) p.2).image v),
      Real.exp (-(s ^ 2) * (p.2 + 1) / 4) ≤ 1 / (20 * s ^ 2) := by
  rw [sum_filter, sum_product, sum_comm]
  refine le_trans ?_ (weight_sum hs n)
  apply sum_le_sum
  intro j _
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sign_count w v two inc b j) (Real.exp_pos _).le

end
end TotalColoring.Divide
