import TotalColoring.DivideScheme
import TotalColoring.DivideQuota

/-! Section 6. Only live vertices index the matrix tests. Symmetry
charges a test seen by an element to the reverse matrix row, where
each live vertex contributes at least once. -/

namespace TotalColoring.Spread

open Finset Divide
open scoped Classical
noncomputable section

structure Tests (V I : Type) [Fintype I] where
  w : Fin 3 → V → V → ℝ
  a : I → V → ℝ
  symm : ∀ i x y, w i x y = w i y x
  matrix : ∀ i x y, 0 ≤ w i x y ∧ w i x y ≤ 1
  other : ∀ i y, 0 ≤ a i y ∧ a i y ≤ 1
  few : ∀ y (j : ℕ),
    ((univ.filter fun i => (1 / 2 : ℝ) ^ j / 2 < a i y ∧ a i y ≤ (1 / 2 : ℝ) ^ j).card : ℝ) ≤
      16 * (2 : ℝ) ^ (3 * j)

variable {X V I : Type} [Fintype X] [DecidableEq V]

abbrev Index (I : Type) (v : X → V) := (Fin 3 × ↥(univ.image v)) ⊕ I

namespace Tests

variable [Fintype I] (T : Tests V I) (v : X → V) {s : ℝ}

def weight : Index I v → X → ℝ
  | .inl (i,y), x => T.w i y.val (v x)
  | .inr i, x => T.a i (v x)

theorem range (i : Index I v) (x : X) : 0 ≤ T.weight v i x ∧ T.weight v i x ≤ 1 := by
  rcases i with ⟨i,y⟩ | i
  · exact T.matrix i y.val (v x)
  · exact T.other i (v x)

private theorem row_total (hs : 85 ≤ s) (total : Fits (T.weight v) s) (x : X) (i : Fin 3) :
    ∑ y : ↥(univ.image v), T.w i (v x) y.val ≤ 2 * s ^ 4 := by
  let z : ↥(univ.image v) := ⟨v x, mem_image_of_mem v (mem_univ x)⟩
  rw [sum_coe_sort _ (T.w i (v x))]
  refine (sum_image_le_of_nonneg (fun y _ => (T.matrix i (v x) y).1)).trans ?_
  exact (total (.inl (i,z))).trans (quota_le hs)

private theorem row_hits (hs : 85 ≤ s) (total : Fits (T.weight v) s)
    (x : X) (j : ℕ) (i : Fin 3) :
    (∑ y : ↥(univ.image v), if x ∈ block (T.weight v (.inl (i,y))) j then (1 : ℝ) else 0) ≤
      4 * s ^ 4 * (2 : ℝ) ^ j := by
  let b := (2 : ℝ) ^ j * 2
  have bp : 0 < b := by unfold b; positivity
  calc
    _ ≤ ∑ y : ↥(univ.image v), T.w i (v x) y.val * b := by
      apply sum_le_sum
      intro y _
      split
      · next h =>
          have lo : (1 / 2 : ℝ) ^ j / 2 < T.w i y.val (v x) := (mem_block.mp h).1
          rw [T.symm i y.val (v x), div_pow, one_pow, div_div] at lo
          exact ((div_lt_iff₀ bp).mp lo).le
      · exact mul_nonneg (T.matrix _ _ _).1 bp.le
    _ ≤ 2 * s ^ 4 * b := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (T.row_total v hs total x i) bp.le
    _ = _ := by unfold b; ring

private theorem budget (hs : 85 ≤ s) (j : ℕ) :
    12 * s ^ 4 * (2 : ℝ) ^ j + 16 * (2 : ℝ) ^ (3 * j) ≤ 100 * s ^ 4 * (2 : ℝ) ^ (4 * j) := by
  have one : 1 ≤ s ^ 4 := one_le_pow₀ (by linarith only [hs])
  have low : (2 : ℝ) ^ j ≤ 2 ^ (4 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
  have mid : (2 : ℝ) ^ (3 * j) ≤ 2 ^ (4 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [mid, mul_le_mul_of_nonneg_left low (show 0 ≤ s ^ 4 by positivity),
    mul_le_mul_of_nonneg_right one (show 0 ≤ (2 : ℝ) ^ (4 * j) by positivity),
    show 0 ≤ (2 : ℝ) ^ (4 * j) by positivity]

theorem incidence (hs : 85 ≤ s) (total : Fits (T.weight v) s) : Incidence (T.weight v) s := by
  intro x j
  rw [← sum_boole, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine le_trans (add_le_add ?_ ?_) (budget hs j)
  · refine (sum_le_sum (fun i _ => T.row_hits v hs total x j i)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    push_cast
    ring
  · simpa only [sum_boole, mem_block, weight] using T.few (v x) j

end Tests
end
end TotalColoring.Spread
