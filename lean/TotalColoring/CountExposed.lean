import TotalColoring.CountWalk
import TotalColoring.Resample

/-! A coordinate already exposed costs at most one. A new coordinate
costs its probability of being open in either copy. No independence
is assumed between different visits to the same coordinate. -/

namespace TotalColoring.Selection.RouteCount

open Finset
open scoped Classical
noncomputable section

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (D : Source P A) (S : Schedule P A)

def mass (B : Finset P) := ∏ p ∈ B, D.pairRate S p

def restricted (B : Finset P) (F : Copies P A → ℝ) :=
  D.copies.avg (fun z => if ∀ p ∈ B, S.either z p then F z else 0)

omit [Fintype P] [DecidableEq P] in
theorem mass_nn (B : Finset P) : 0 ≤ mass D S B :=
  prod_nonneg fun p _ => (D.pair_bounds S p).1

theorem unit (B : Finset P) :
    restricted D S B (fun _ => 1) = mass D S B := by
  rw [mass, ← D.all_open S B]
  unfold restricted Law.avg Law.prob
  refine sum_congr rfl fun z _ => ?_
  dsimp only
  by_cases h : ∀ p ∈ B, S.either z p
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

omit [Fintype P] in
theorem add_vertex (B U : Finset P) (w : P → ℝ) {a b : ℝ}
    (hw : ∀ p, 0 ≤ w p) (cap : ∀ p, w p ≤ 1) (small : (B.card : ℝ) ≤ a)
    (bound : ∑ p ∈ U, w p * D.pairRate S p ≤ b) :
    ∑ p ∈ U, w p * mass D S (insert p B) ≤ (b + a) * mass D S B := by
  have cmp (p : P) : w p * mass D S (insert p B) ≤
      (w p * D.pairRate S p + if p ∈ B then 1 else 0) * mass D S B := by
    by_cases hp : p ∈ B
    · rw [insert_eq_of_mem hp, ite_eq_left hp]
      exact mul_le_mul_of_nonneg_right ((cap p).trans
        (le_add_of_nonneg_left (mul_nonneg (hw p) (D.pair_bounds S p).1))) (mass_nn D S B)
    · rw [ite_eq_right hp, add_zero, mass, prod_insert hp, mass, mul_assoc]
  refine (sum_le_sum (s := U) (fun p _ => cmp p)).trans ?_
  rw [← sum_mul, sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_right
    (add_le_add bound ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans small))
    (mass_nn D S B)

theorem weighted (B U : Finset P) (w : P → ℝ)
    (F : P → Copies P A → ℝ) (G : Copies P A → ℝ) :
    restricted D S B (fun z =>
      (∑ p ∈ U, if S.either z p then w p * F p z else 0) * G z) =
    ∑ p ∈ U, w p * restricted D S (insert p B) (fun z => F p z * G z) := by
  unfold restricted Law.avg
  simp only [sum_mul, mul_sum]
  rw [sum_comm (s := U)]
  refine sum_congr rfl fun z _ => ?_
  by_cases inside : ∀ p ∈ B, S.either z p
  · rw [ite_eq_left inside, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : S.either z p
    · have all : ∀ y ∈ insert p B, S.either z y :=
        fun y hy => (mem_insert.mp hy).elim (fun h => h.symm ▸ hp) (inside y)
      rw [ite_eq_left hp, ite_eq_left all]
      ring
    · have fail : ¬ ∀ y ∈ insert p B, S.either z y := fun h => hp (h _ (mem_insert_self _ _))
      rw [ite_eq_right hp, ite_eq_right fail]
      ring
  · rw [ite_eq_right inside, mul_zero]
    symm
    exact sum_eq_zero fun p _ => by simp [inside]

end
end TotalColoring.Selection.RouteCount
