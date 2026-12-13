import TotalColoring.RoundSigned

/-! A row of a signed sum sees only the signs meeting that row.
Changing one sign moves the row by at most four in absolute sum.
Expand the inner product difference one row at a time. -/

namespace TotalColoring.Round

open Finset
open scoped Classical
noncomputable section

variable {V P : Type} [Fintype P]

def touches (B : P → V → V → ℝ) (x : V) := univ.filter fun i => ∃ z, B i x z ≠ 0

@[simp] theorem mem_touches (B : P → V → V → ℝ) (x : V) (i : P) :
    i ∈ touches B x ↔ ∃ z, B i x z ≠ 0 := by
  simp [touches]

theorem signed_depends (B : P → V → V → ℝ) (x : V) (f g : P → Bool)
    (agree : ∀ i ∈ touches B x, f i = g i) (z : V) :
    signed B f x z = signed B g x z := by
  unfold signed
  apply sum_congr rfl
  intro i _
  by_cases h : B i x z = 0
  · simp [h]
  · rw [agree i ((mem_touches B x i).mpr ⟨z, h⟩)]

variable [Fintype V]

theorem gram_depends [DecidableEq P] (B : P → V → V → ℝ) (x y : V) (f g : P → Bool)
    (agree : ∀ i ∈ touches B x ∪ touches B y, f i = g i) :
    gram (signed B f) x y = gram (signed B g) x y := by
  unfold gram
  apply sum_congr rfl
  intro z _
  rw [signed_depends B x f g (fun i h => agree i (mem_union.mpr (.inl h))) z,
    signed_depends B y f g (fun i h => agree i (mem_union.mpr (.inr h))) z]

theorem signed_change (B : P → V → V → ℝ) (row : ∀ i x, ∑ y, |B i x y| ≤ 2)
    (i : P) (f g : P → Bool) (agree : ∀ j, j ≠ i → f j = g j) (x : V) :
    ∑ y, |signed B f x y - signed B g x y| ≤ 4 := by
  calc
    _ ≤ ∑ y, (|B i x y| + |B i x y|) := by
      apply sum_le_sum
      intro y _
      unfold signed
      rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
      · refine (abs_sub _ _).trans ?_
        cases f i <;> cases g i <;> simp
      · intro j _ hj
        rw [agree j hj, sub_self]
    _ ≤ 4 := by
      rw [sum_add_distrib]
      linarith only [row i x]

theorem gram_change (B : P → V → V → ℝ) {k : ℝ} (pos : 0 ≤ k)
    (row : ∀ i x, ∑ y, |B i x y| ≤ 2) (entry : ∀ f x y, |signed B f x y| ≤ k)
    (i : P) (f g : P → Bool) (agree : ∀ j, j ≠ i → f j = g j) (x y : V) :
    |gram (signed B f) x y - gram (signed B g) x y| ≤ 8 * k := by
  let F := signed B f
  let G := signed B g
  unfold gram
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ z, |F x z * F y z - G x z * G y z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, (|F x z - G x z| * k + |F y z - G y z| * k) := by
      apply sum_le_sum
      intro z _
      rw [show F x z * F y z - G x z * G y z =
        (F x z - G x z) * F y z + (F y z - G y z) * G x z by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (entry f y z) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (entry g x z) (abs_nonneg _))
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ pos
      exact (add_le_add (signed_change B row i f g agree x)
        (signed_change B row i f g agree y)).trans (by norm_num)

end
end TotalColoring.Round
