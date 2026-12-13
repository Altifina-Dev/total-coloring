import TotalColoring.HostRows

/-!
# Counting edges by row intersections

The sum of squared degrees into a row set is governed by pairwise row
intersections. Cauchy–Schwarz bounds the deviation for every row set
simultaneously. This controls both the number of transfers needed to
correct the column degrees and the edge count in small rectangles.
-/

namespace TotalColoring.Host

open Finset
open scoped Classical

noncomputable section

variable {X Z : Type} [DecidableEq Z]

def colSum (F : X → Finset Z) (A : Finset X) (z : Z) : ℝ :=
  ∑ x ∈ A, hit (F x) z

def mass (F : X → Finset Z) (A : Finset X) : ℝ :=
  ∑ x ∈ A, ((F x).card : ℝ)

def count (F : X → Finset Z) (A : Finset X) (B : Finset Z) : ℝ :=
  ∑ z ∈ B, colSum F A z

theorem count_le (F : X → Finset Z) (A : Finset X) (B : Finset Z) :
    count F A B ≤ (B.card : ℝ) * A.card := by
  refine le_trans (sum_le_sum (g := fun _ => (A.card : ℝ)) fun z _ => ?_) (by simp)
  refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => ?_) (by simp)
  unfold hit
  split <;> norm_num

theorem cauchy (A : Finset X) (f : X → ℝ) :
    (∑ x ∈ A, f x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f

variable [Fintype Z]

theorem sum_colSum (F : X → Finset Z) (A : Finset X) :
    ∑ z, colSum F A z = mass F A := by
  unfold colSum mass
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_hit _

def discrepancy (F : X → Finset Z) (A : Finset X) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, dev (F x) (F y)

theorem second_moment (F : X → Finset Z) (A : Finset X) :
    (∑ z, colSum F A z ^ 2) = discrepancy F A + mass F A ^ 2 / Fintype.card Z := by
  have swap (x : X) :
      (∑ y ∈ A, overlap (F x) (F y)) = ∑ z, hit (F x) z * colSum F A z := by
    simp_rw [overlap_eq, colSum, mul_sum]
    rw [sum_comm]
  have sums : (∑ x ∈ A, ∑ y ∈ A, overlap (F x) (F y)) = ∑ z, colSum F A z ^ 2 := by
    simp_rw [swap]
    rw [sum_comm]
    simp only [← sum_mul, pow_two, colSum]
  unfold discrepancy dev mass
  simp only [sum_sub_distrib, div_eq_mul_inv, ← mul_sum, ← sum_mul, sums, ← pow_two]
  ring

variable [Fintype X]

theorem discrepancy_sq (F : X → Finset Z) (A : Finset X) :
    discrepancy F A ^ 2 ≤ (A.card : ℝ) ^ 2 * energy F univ := by
  have sub : energy F A ≤ energy F univ := by
    unfold energy
    refine le_trans (sum_le_sum fun x _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun x _ _ => sum_nonneg fun y _ => sq_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun y _ _ => sq_nonneg _
  refine le_trans (cauchy A fun x => ∑ y ∈ A, dev (F x) (F y))
    (le_trans ?_ (mul_le_mul_of_nonneg_left sub (sq_nonneg _)))
  rw [pow_two, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [energy, mul_sum]
  exact sum_le_sum fun x _ => cauchy A fun y => dev (F x) (F y)

theorem discrepancy_le (F : X → Finset Z) (A : Finset X) {b : ℝ} (hb : 0 ≤ b)
    (bound : energy F univ ≤ b ^ 2) : discrepancy F A ≤ A.card * b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (discrepancy_sq F A).trans (mul_le_mul_of_nonneg_left bound (sq_nonneg _))

theorem variance [Nonempty Z] (F : X → Finset Z) {d : ℝ}
    (total : mass F univ = Fintype.card Z * d) :
    (∑ z, (colSum F univ z - d) ^ 2) = discrepancy F univ := by
  have pos : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, second_moment, sum_colSum, total]
  field_simp
  ring

theorem sum_abs_sq [Nonempty Z] (F : X → Finset Z) {d : ℝ}
    (total : mass F univ = Fintype.card Z * d) {b : ℝ} (hb : 0 ≤ b)
    (bound : energy F univ ≤ b ^ 2) :
    (∑ z, |colSum F univ z - d|) ^ 2 ≤ Fintype.card Z * (Fintype.card X * b) := by
  have h := cauchy univ fun z => |colSum F univ z - d|
  simp only [sq_abs, variance F total, card_univ] at h
  have e := discrepancy_le F univ hb bound
  rw [card_univ] at e
  exact h.trans (mul_le_mul_of_nonneg_left e (by positivity))

theorem count_sq (F : X → Finset Z) (A : Finset X) (B : Finset Z)
    {b : ℝ} (hb : 0 ≤ b) (bound : energy F univ ≤ b ^ 2) :
    count F A B ^ 2 ≤ B.card * (A.card * b + mass F A ^ 2 / Fintype.card Z) := by
  refine (cauchy B (colSum F A)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun z _ _ => sq_nonneg _).trans ?_
  rw [second_moment]
  exact add_le_add_left (discrepancy_le F A hb bound) _

end

end TotalColoring.Host
