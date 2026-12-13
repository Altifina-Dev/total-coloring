import TotalColoring.Coarea

/-! Extend a walk by an isolated component on unused vertices.
The extension is symmetric, has no diagonal entries and never
takes an active walk to an unused vertex. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] (Z : Finset V)

def idle : Matrix V V ℝ :=
  Matrix.of fun x y => if x ∈ Z ∧ y ∈ Z ∧ x ≠ y then 1 / ((Z.card : ℝ) - 1) else 0

theorem idle_sym : (idle Z)ᵀ = idle Z := by
  ext x y
  simp only [transpose_apply, idle, of_apply, ne_eq, eq_comm (a := y) (b := x)]
  simp only [and_left_comm]

theorem idle_diag (x : V) : idle Z x x = 0 := by simp [idle]

theorem idle_off {x : V} (hx : x ∉ Z) (y) : idle Z x y = 0 := by simp [idle,hx]

theorem idle_hit {x y : V} (h : 0 < idle Z x y) : x ∈ Z ∧ y ∈ Z ∧ x ≠ y := by
  rw [idle,of_apply] at h
  split at h
  · assumption
  · exact (lt_irrefl _ h).elim

theorem idle_nn (x y : V) : 0 ≤ idle Z x y := by
  rw [idle,of_apply]
  split
  next h =>
    have le : (1:ℝ) ≤ Z.card := by
      exact_mod_cast (show 1 ≤ Z.card from card_pos.mpr ⟨x,h.1⟩)
    exact div_nonneg zero_le_one (sub_nonneg.mpr le)
  · exact le_rfl

theorem idle_row [Fintype V] {x : V} (hx : x ∈ Z) (big : 2 ≤ Z.card) : ∑ y, idle Z x y = 1 := by
  have eq : (univ.filter fun y => x ∈ Z ∧ y ∈ Z ∧ x ≠ y) = Z.erase x := by
    ext y
    simp [hx, and_comm, ne_comm]
  have lt : 1 < (Z.card : ℝ) := by exact_mod_cast (show 1 < Z.card from big)
  simp only [idle, of_apply, ← sum_filter, eq, sum_const, nsmul_eq_mul, card_erase_of_mem hx,
    Nat.cast_sub (show 1 ≤ Z.card by omega), Nat.cast_one, ← mul_div_assoc, mul_one,
    div_self (sub_pos.mpr lt).ne']

theorem idle_cap {d : ℕ} (dp : 0 < d) (big : Z.Nonempty → d+1 ≤ Z.card) (x y : V) :
    idle Z x y ≤ 1 / (d : ℝ) := by
  rw [idle,of_apply]
  split
  next h =>
    have le : (d:ℝ) + 1 ≤ Z.card := by exact_mod_cast big ⟨x,h.1⟩
    exact one_div_le_one_div_of_le (by positivity) (le_sub_iff_add_le.mpr le)
  · positivity

theorem idle_kernel [Fintype V] {A : Matrix V V ℝ} (h : Kernel A) (zero : ∀ x ∈ Z, ∀ y, A x y = 0)
    (big : Z.Nonempty → 2 ≤ Z.card) : Kernel (A + idle Z) := by
  refine ⟨fun x y => add_nonneg (h.nn x y) (idle_nn Z x y),
    by rw [transpose_add,h.sym,idle_sym], ?_⟩
  intro x
  by_cases hx : x ∈ Z
  · simp only [add_apply,zero x hx,zero_add,idle_row Z hx (big ⟨x,hx⟩), le_refl]
  · simpa only [add_apply,idle_off Z hx,add_zero] using h.row x

end
end TotalColoring.StoppedWalk
