import TotalColoring.Level

/-! Section 7. A single bound on the mass sent to a subset of possible
ends. The error proportional to loss pays for steps with high loss.
This permits direct telescoping without enumerating the exceptional steps. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] {M A : Matrix V V ℝ}

noncomputable def advance (M A : Matrix V V ℝ) (f : V → ℝ) : V → ℝ := M *ᵥ (A *ᵥ f)

noncomputable def trail (M A : Matrix V V ℝ) : ℕ → (V → ℝ) → (V → ℝ)
  | 0, _ => 0
  | n + 1, f => f + advance M A (trail M A n f)

theorem advance_trail (M A : Matrix V V ℝ) (n : ℕ) (f : V → ℝ) :
    advance M A (trail M A n f) = trail M A n (advance M A f) := by
  induction n with
  | zero => simp [trail, advance]
  | succ n ih =>
    rw [trail, trail, ← ih]
    simp only [advance, mulVec_add]

theorem path_column (M A : Matrix V V ℝ) (n : ℕ) (x : V) :
    (fun y => paths M A n y x) = trail M A n (fun y => M y x) := by
  induction n with
  | zero => funext y; simp [paths, trail]
  | succ n ih =>
    rw [paths, trail, ← ih]
    funext y
    simp only [advance, Pi.add_apply, Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct]

theorem kept_column (M A : Matrix V V ℝ) (n : ℕ) (x : V) :
    (fun y => kept M A n y x) =
      advance M A (trail M A n (advance M A (fun y => M y x))) := by
  rw [← advance_trail, ← path_column]
  funext y
  simp only [kept, advance, Matrix.mul_apply, mulVec, dotProduct]

theorem Kernel.apply_cap (h : Kernel A) {p : ℝ} (pos : 0 ≤ p) {f : V → ℝ}
    (cap : ∀ i, f i ≤ p) (x : V) : (A *ᵥ f) x ≤ p := by
  calc
    _ ≤ (∑ y, A x y) * p := by
      rw [sum_mul]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (cap y) (h.nn x y)
    _ ≤ _ := mul_le_of_le_one_left pos (h.row x)

theorem point_cap (A : Matrix V V ℝ) {p : ℝ} (pos : 0 ≤ p) (cap : ∀ x y, A x y ≤ p)
    {f : V → ℝ} (nn : ∀ i, 0 ≤ f i) (mass : ∑ i, f i ≤ 1) (x : V) : (A *ᵥ f) x ≤ p := by
  calc
    _ ≤ p * ∑ y, f y := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (cap x y) (nn y)
    _ ≤ _ := mul_le_of_le_one_right pos mass

/-- Only the coordinates in W can be used in a row of M at an allowed end.
At most k exceptional coordinates in W have input above the baseline. -/
theorem Kernel.spread [DecidableEq V] (h : Kernel M) (U W : Finset V)
    (support : ∀ x ∈ U, ∀ y ∉ W, M x y = 0)
    {g : V → ℝ} {b p k : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (cap : ∀ y, g y ≤ p) (few : ((above g b ∩ W).card : ℝ) ≤ k) :
    ∑ y ∈ U, (M *ᵥ g) y ≤ U.card * b + k * p := by
  let T := above g b ∩ W
  let f (z : V) := if z ∈ T then p else 0
  have nonneg (z : V) : 0 ≤ f z := by unfold f; split <;> first | exact hp | exact le_rfl
  have row (x : V) (hx : x ∈ U) : (M *ᵥ g) x ≤ b + (M *ᵥ f) x := by
    calc
      _ ≤ (M *ᵥ ((fun _ => b) + f)) x := by
        apply sum_le_sum
        intro y _
        by_cases hy : y ∈ W
        · apply mul_le_mul_of_nonneg_left _ (h.nn x y)
          by_cases big : b < g y
          · have ht : y ∈ T := mem_inter.mpr ⟨mem_above.mpr big, hy⟩
            simp only [Pi.add_apply, f, ite_eq_left ht]
            exact (cap y).trans (le_add_of_nonneg_left hb)
          · exact (not_lt.mp big).trans (le_add_of_nonneg_right (nonneg y))
        · simp only [support x hx y hy, zero_mul, le_refl]
      _ ≤ _ := by
        rw [mulVec_add, Pi.add_apply]
        exact add_le_add (h.apply_cap hb (fun _ => le_rfl) x) le_rfl
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  apply add_le_add le_rfl
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun x _ _ => h.positive nonneg x)).trans ((h.mass nonneg).trans ?_)
  unfold f
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right few hp

end TotalColoring.StoppedWalk
