import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite stopped walks of Section 7, pages 46–47.

M is the matching matrix, A the damped jump matrix and ρ the stopping
probability on arrival. At a stop-or-jump decision the discarded mass is
1 - ρ z - ∑ w, A z w. Missed vertices are allowed to have a zero row in M.
-/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V]

/-- Sum of walk weights before multiplying each column by its own
stopping probability. There are fewer than n jumps. -/
noncomputable def paths (M A : Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => 0
  | n + 1 => M + M * (A * paths M A n)

/-- Keep precisely the terms with two through n+1 jumps. -/
noncomputable def kept (M A : Matrix V V ℝ) (n : ℕ) :=
  M * (A * (M * (A * paths M A n)))

theorem split (M A : Matrix V V ℝ) (n : ℕ) :
    paths M A (n + 2) = paths M A 2 + kept M A n := by
  simp only [paths, kept, mul_add, add_assoc, mul_zero, add_zero]

private theorem commute (M A : Matrix V V ℝ) (n : ℕ) :
    M * (A * paths M A n) = (paths M A n * A) * M := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths, mul_add, mul_add, add_mul, add_mul]
    rw [ih]
    simp only [Matrix.mul_assoc, ← ih]

theorem symmetric (M A : Matrix V V ℝ) (hm : Mᵀ = M) (ha : Aᵀ = A) (n : ℕ) :
    (paths M A n)ᵀ = paths M A n := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths, transpose_add, transpose_mul, transpose_mul, hm, ha, ih, commute]

theorem kept_symmetric (M A : Matrix V V ℝ) (hm : Mᵀ = M) (ha : Aᵀ = A) (n : ℕ) :
    (kept M A n)ᵀ = kept M A n := by
  have h := symmetric M A hm ha (n + 2)
  rw [split, transpose_add, symmetric M A hm ha 2] at h
  exact add_left_cancel h

/-- All decisions are substochastic. The separate lower bounds used for
the mass estimate are not needed for reversibility. -/
structure Law (M A : Matrix V V ℝ) (ρ : V → ℝ) : Prop where
  match_nonneg : ∀ x y, 0 ≤ M x y
  jump_nonneg : ∀ x y, 0 ≤ A x y
  stop_nonneg : ∀ x, 0 ≤ ρ x
  match_sum : ∀ x, ∑ y, M x y ≤ 1
  jump_sum : ∀ x, ρ x + ∑ y, A x y ≤ 1

variable {M A : Matrix V V ℝ} {ρ : V → ℝ}

private theorem prod_nonneg {B C : Matrix V V ℝ} (b : ∀ x y, 0 ≤ B x y)
    (c : ∀ x y, 0 ≤ C x y) (x y : V) : 0 ≤ (B * C) x y := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg (b x z) (c z y)

theorem Law.path_nonneg (h : Law M A ρ) (n : ℕ) (x y : V) :
    0 ≤ paths M A n x y := by
  induction n generalizing x y with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths, Matrix.add_apply]
    exact add_nonneg (h.match_nonneg x y)
      (prod_nonneg h.match_nonneg (prod_nonneg h.jump_nonneg ih) x y)

theorem Law.kept_nonneg (h : Law M A ρ) (n : ℕ) (x y : V) :
    0 ≤ kept M A n x y :=
  prod_nonneg h.match_nonneg (prod_nonneg h.jump_nonneg
    (prod_nonneg h.match_nonneg (prod_nonneg h.jump_nonneg (h.path_nonneg n)))) x y

theorem next_mass (M A : Matrix V V ℝ) (ρ : V → ℝ) (n : ℕ) :
    paths M A (n + 1) *ᵥ ρ = M *ᵥ (ρ + A *ᵥ (paths M A n *ᵥ ρ)) := by
  rw [paths, add_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private theorem row_le {B : Matrix V V ℝ} {f : V → ℝ}
    (b : ∀ x y, 0 ≤ B x y) (hf : ∀ i, f i ≤ 1) (x : V) :
    (B *ᵥ f) x ≤ ∑ y, B x y := by
  change (∑ y, B x y * f y) ≤ _
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (b x y) (hf y)

theorem Law.stopped_mass (h : Law M A ρ) (n : ℕ) (x : V) :
    (paths M A n *ᵥ ρ) x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [paths]
  | succ n ih =>
    rw [next_mass]
    refine le_trans (row_le h.match_nonneg ?_ x) (h.match_sum x)
    intro z
    exact (add_le_add_right (row_le h.jump_nonneg ih z) (ρ z)).trans (h.jump_sum z)

theorem Law.kept_mass (h : Law M A ρ) (n : ℕ) (x : V) :
    ∑ y, kept M A n x y * ρ y ≤ 1 := by
  have upper := h.stopped_mass (n + 2) x
  rw [split, add_mulVec, Pi.add_apply] at upper
  have pos : 0 ≤ (paths M A 2 *ᵥ ρ) x :=
    sum_nonneg fun y _ => mul_nonneg (h.path_nonneg 2 x y) (h.stop_nonneg y)
  exact (le_add_of_nonneg_left pos).trans upper

/-- The total mass received from all starts with common stopping rate σ
is at most the ratio of the terminal stopping rate to σ. -/
theorem Law.column (h : Law M A ρ) (hm : Mᵀ = M) (ha : Aᵀ = A) (n : ℕ)
    (S : Finset V) {σ : ℝ} (pos : 0 < σ) (same : ∀ x ∈ S, ρ x = σ) (y : V) :
    ∑ x ∈ S, kept M A n x y * ρ y ≤ ρ y / σ := by
  rw [le_div_iff₀ pos, sum_mul]
  have sym := kept_symmetric M A hm ha n
  have bound : ∑ x ∈ S, kept M A n y x * ρ x ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => mul_nonneg (h.kept_nonneg n y x) (h.stop_nonneg x))).trans (h.kept_mass n y)
  calc
    _ = (∑ x ∈ S, kept M A n y x * ρ x) * ρ y := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      have flip : kept M A n x y = kept M A n y x :=
        congrArg (fun B : Matrix V V ℝ => B y x) sym
      rw [same x hx, flip]
      ring
    _ ≤ _ := mul_le_of_le_one_left (h.stop_nonneg y) bound

end TotalColoring.StoppedWalk
