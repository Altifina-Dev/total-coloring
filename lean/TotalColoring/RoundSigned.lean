import TotalColoring.RoundGram
import TotalColoring.DivideTailMoment
import TotalColoring.Resample

/-! Independent fair signs cancel all mixed terms in the expected
row inner product. The remaining terms are the inner products for
the individual contributions. -/

namespace TotalColoring.Round

open Finset Selection
noncomputable section

variable {V P : Type} [Fintype P]

def signed (B : P → V → V → ℝ) (f : P → Bool) (x y : V) :=
  ∑ i, if f i then B i x y else -B i x y

variable [DecidableEq P]

private theorem mean_sign (i : P) (a : ℝ) :
    (Divide.fair P).law.avg (fun f => if f i then a else -a) = 0 := by
  calc
    _ = ∑ b : Bool, bitMass (1 / 2) b * (if b then a else -a) :=
      bernoulli_avg_coordinate (fun _ => 1 / 2) (fun _ => by norm_num) i
        (fun b => if b then a else -a)
    _ = 0 := by simp [bitMass]; ring

theorem signed_zero (B : P → V → V → ℝ) (x y : V) :
    (Divide.fair P).law.avg (fun f => signed B f x y) = 0 := by
  simp only [signed, Law.avg_sum, mean_sign, sum_const_zero]

private theorem mean_pair (i j : P) (a b : ℝ) :
    (Divide.fair P).law.avg (fun f => (if f i then a else -a) * (if f j then b else -b)) =
      if i = j then a * b else 0 := by
  by_cases h : i = j
  · subst j
    have same : (fun f : P → Bool => (if f i then a else -a) * (if f i then b else -b)) =
        fun _ => a * b := by
      funext f
      cases f i <;> simp
    rw [same, Law.avg_const, ite_eq_left rfl]
  · let F (k : P) (t : Bool) :=
      if k = i then (if t then a else -a) else (if t then b else -b)
    have miss : i ∉ ({j} : Finset P) := by simpa using h
    have zero : ∑ t, bitMass (1 / 2) t * F i t = 0 := by simp [F, bitMass]; ring
    calc
      _ = (Divide.fair P).law.avg (fun f => ∏ k ∈ ({i, j} : Finset P), F k (f k)) := by
        simp only [prod_insert miss, prod_singleton, F, ite_true, ite_eq_right (Ne.symm h)]
      _ = ∏ k ∈ ({i, j} : Finset P), ∑ t, bitMass (1 / 2) t * F k t :=
        bernoulli_avg_product (fun _ => 1 / 2) (fun _ => by norm_num) _ F
      _ = _ := by rw [prod_insert miss, zero, zero_mul, ite_eq_right h]

theorem signed_product (B : P → V → V → ℝ) (x y z : V) :
    (Divide.fair P).law.avg (fun f => signed B f x z * signed B f y z) =
      ∑ i, B i x z * B i y z := by
  simp only [signed, Finset.sum_mul, Finset.mul_sum, Law.avg_sum, mean_pair,
    sum_ite_eq', mem_univ, ite_true]

variable [Fintype V]

theorem mean_gram_eq (B : P → V → V → ℝ) (x y : V) :
    (Divide.fair P).law.avg (fun f => gram (signed B f) x y) = ∑ i, gram (B i) x y := by
  simp only [gram, Law.avg_sum, signed_product]
  rw [sum_comm]

theorem mean_gram (B : P → V → V → ℝ) {m : ℝ} (symm : ∀ i x y, B i x y = B i y x)
    (row : ∀ i x, ∑ y, |B i x y| ≤ 2) (total : ∀ x, ∑ i, ∑ y, |B i x y| ≤ m)
    (x : V) : ∑ y, |(Divide.fair P).law.avg (fun f => gram (signed B f) x y)| ≤ 2 * m := by
  have one (i : P) : ∑ y, |gram (B i) x y| ≤ 2 * ∑ z, |B i x z| := by
    calc
      _ ≤ ∑ y, ∑ z, |B i x z * B i y z| := sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
      _ = ∑ z, |B i x z| * ∑ y, |B i z y| := by
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro y _
        rw [abs_mul, symm i y z]
      _ ≤ _ := by
        rw [mul_comm, Finset.sum_mul]
        exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (row i z) (abs_nonneg _)
  simp_rw [mean_gram_eq]
  calc
    _ ≤ ∑ y, ∑ i, |gram (B i) x y| := sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ y, |gram (B i) x y| := sum_comm
    _ ≤ ∑ i, 2 * ∑ y, |B i x y| := sum_le_sum fun i _ => one i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (total x) (by norm_num)

end
end TotalColoring.Round
