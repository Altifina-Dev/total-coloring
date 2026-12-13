import TotalColoring.SimpleWalk

/-! The sum of simple trajectories. The entrywise upper bound lets all
upper estimates for the full walk pass to the restricted walk. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    {M A : Matrix V V ℝ} {Q P : Family V}

theorem avoid_nonneg (h : Kernel M) (B : Finset V) (x y : V) :
    0 ≤ avoid M B x y := by unfold avoid; split <;> first | exact le_rfl | exact h.nn _ _

theorem avoid_le (h : Kernel M) (B : Finset V) (x y : V) :
    avoid M B x y ≤ M x y := by unfold avoid; split <;> first | exact le_rfl | exact h.nn _ _

theorem front_zero (M A : Matrix V V ℝ) : front M A 0 = 0 := by
  funext B
  ext x y
  simp [front]

theorem front_add (M A : Matrix V V ℝ) (P Q : Family V) :
    front M A (P + Q) = front M A P + front M A Q := by
  funext B
  ext x y
  simp only [front, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, mul_add, sum_add_distrib]

noncomputable def clean (M A : Matrix V V ℝ) : ℕ → Family V
  | 0 => 0
  | n + 1 => base M + front M A (clean M A n)

noncomputable def simpleKept (M A : Matrix V V ℝ) (n : ℕ) : Family V :=
  front M A (front M A (clean M A n))

theorem clean_split (M A : Matrix V V ℝ) (n : ℕ) :
    clean M A (n + 2) = clean M A 2 + simpleKept M A n := by
  simp only [clean, front_zero, add_zero, front_add, simpleKept, add_assoc]

theorem clean_succ (M A : Matrix V V ℝ) (n : ℕ) :
    clean M A (n + 1) = clean M A n + slice M A n := by
  induction n with
  | zero => simp [clean, slice, front_zero]
  | succ n ih =>
    conv_lhs => rw [clean, ih, front_add]
    conv_rhs => rw [clean, slice]
    rw [add_assoc]

theorem clean_symmetric (hm : Kernel M) (ha : Kernel A) (n : ℕ) (B : Finset V) :
    (clean M A n B)ᵀ = clean M A n B := by
  induction n with
  | zero => simp [clean]
  | succ n ih =>
    rw [clean_succ, Pi.add_apply, transpose_add, ih]
    ext x y
    simp only [Matrix.add_apply, Matrix.transpose_apply, slice_symm hm ha n B y x]

theorem simple_symmetric (hm : Kernel M) (ha : Kernel A) (n : ℕ) (B : Finset V) :
    (simpleKept M A n B)ᵀ = simpleKept M A n B := by
  have eq := clean_symmetric hm ha (n + 2) B
  rw [clean_split, Pi.add_apply, transpose_add, clean_symmetric hm ha 2] at eq
  exact add_left_cancel eq

def Below (Q : Family V) (P : Matrix V V ℝ) : Prop :=
  ∀ B x y, 0 ≤ Q B x y ∧ Q B x y ≤ P x y

theorem Below.next (hm : Kernel M) (ha : Kernel A) {T : Matrix V V ℝ} (le : Below Q T) :
    Below (front M A Q) (M * (A * T)) := by
  intro B x y
  simp only [front, Matrix.of_apply, Matrix.mul_apply, mul_sum, ← mul_assoc]
  constructor
  · exact sum_nonneg fun z _ => sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (avoid_nonneg hm B x z) (ha.nn z w)) (le _ w y).1
  · exact sum_le_sum fun z _ => sum_le_sum fun w _ =>
      mul_le_mul (mul_le_mul_of_nonneg_right (avoid_le hm B x z) (ha.nn z w))
        (le _ w y).2 (le _ w y).1 (mul_nonneg (hm.nn x z) (ha.nn z w))

theorem clean_below (hm : Kernel M) (ha : Kernel A) (n : ℕ) :
    Below (clean M A n) (paths M A n) := by
  induction n with
  | zero => intro B x y; simp [clean, paths]
  | succ n ih =>
    intro B x y
    rw [clean, paths, Pi.add_apply, Matrix.add_apply, Matrix.add_apply]
    have cmp := ih.next hm ha B x y
    exact ⟨add_nonneg (avoid_nonneg hm B x y) cmp.1, add_le_add (avoid_le hm B x y) cmp.2⟩

theorem simple_below (hm : Kernel M) (ha : Kernel A) (n : ℕ) :
    Below (simpleKept M A n) (kept M A n) :=
  ((clean_below hm ha n).next hm ha).next hm ha

end TotalColoring.StoppedWalk
