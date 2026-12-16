import MultiSplit.FlowRows

/-! Exact integral rows and strict unit error in the other rows. -/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical

theorem round_error_lt {t : ℝ} {m : ℕ} (ht : 0 ≤ t) (h : ⌊t⌋₊ ≤ m ∧ m ≤ ⌈t⌉₊) :
    |(m : ℝ) - t| < 1 := by
  have lo : (⌊t⌋₊ : ℝ) ≤ m := Nat.cast_le.mpr h.1
  have hi : (m : ℝ) ≤ ⌈t⌉₊ := Nat.cast_le.mpr h.2
  rw [abs_lt]
  exact ⟨by linarith only [lo, Nat.lt_floor_add_one t],
    by linarith only [hi, Nat.ceil_lt_add_one ht]⟩

theorem round_error {t : ℝ} {m : ℕ} (ht : 0 ≤ t) (h : ⌊t⌋₊ ≤ m ∧ m ≤ ⌈t⌉₊) :
    |(m : ℝ) - t| ≤ 1 :=
  (round_error_lt ht h).le

variable {E L : Type} {F : Finset E} {a : E → L} {x : E → ℝ} {f : E → ℕ}

theorem Rows.exact (h : Rows F a x f) (i : L) {m : ℕ}
    (int : (∑ e ∈ row a F i, x e) = (m : ℝ)) : (∑ e ∈ row a F i, f e) = m := by
  have bound := h i
  rw [int, Nat.floor_natCast, Nat.ceil_natCast] at bound
  exact le_antisymm bound.2 bound.1

theorem Rows.error (h : Rows F a x f) (nn : ∀ e ∈ F, 0 ≤ x e) (i : L) :
    |((∑ e ∈ row a F i, f e : ℕ) : ℝ) - ∑ e ∈ row a F i, x e| < 1 :=
  round_error_lt (sum_nonneg fun e he => nn e (filter_subset _ _ he)) (h i)

end MultiTotal.Division
