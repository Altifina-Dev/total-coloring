import TotalColoring.WalkFlow

/-! Quadratic estimates in Section 7. The variance bound at each row
includes the effect of a missing part of the row sum. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V]

structure Kernel (A : Matrix V V ℝ) : Prop where
  nn : ∀ x y, 0 ≤ A x y
  sym : Aᵀ = A
  row : ∀ x, ∑ y, A x y ≤ 1

noncomputable def normSq (f : V → ℝ) : ℝ := ∑ x, f x ^ 2

noncomputable def energy (A : Matrix V V ℝ) (g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, A x y * (g x - g y) ^ 2

namespace Kernel

variable {A : Matrix V V ℝ} (h : Kernel A)

include h

theorem flip (x y : V) : A x y = A y x :=
  congrArg (fun B : Matrix V V ℝ => B y x) h.sym

theorem positive {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (x : V) : 0 ≤ (A *ᵥ f) x :=
  sum_nonneg fun y _ => mul_nonneg (h.nn x y) (hf y)

theorem mass {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ x, (A *ᵥ f) x ≤ ∑ x, f x := by
  change (∑ x, ∑ y, A x y * f y) ≤ _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← sum_mul]
  apply mul_le_of_le_one_left (hf y)
  simpa only [h.flip y] using h.row y

theorem variance (f : V → ℝ) (x : V) :
    (∑ y, A x y * ((A *ᵥ f) x - f y) ^ 2) ≤
      (A *ᵥ (fun i => f i ^ 2)) x - (A *ᵥ f) x ^ 2 := by
  let m := (A *ᵥ f) x
  have eq (y : V) : A x y * (m - f y) ^ 2 =
      A x y * m ^ 2 - 2 * m * (A x y * f y) + A x y * f y ^ 2 := by ring
  change (∑ y, A x y * (m - f y) ^ 2) ≤ (∑ y, A x y * f y ^ 2) - m ^ 2
  simp only [eq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  have avg : ∑ y, A x y * f y = m := rfl
  rw [avg]
  linarith only [mul_le_of_le_one_left (sq_nonneg m) (h.row x)]

theorem loss (f : V → ℝ) :
    (∑ x, ∑ y, A x y * ((A *ᵥ f) x - f y) ^ 2) ≤ normSq f - normSq (A *ᵥ f) := by
  refine (sum_le_sum (s := univ) (fun x _ => h.variance f x)).trans ?_
  rw [sum_sub_distrib]
  exact sub_le_sub (h.mass (fun i => sq_nonneg (f i))) le_rfl

theorem contraction (f : V → ℝ) : normSq (A *ᵥ f) ≤ normSq f := by
  apply sub_nonneg.mp
  exact le_trans (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (h.nn x y) (sq_nonneg _)) (h.loss f)

theorem energy_le (f : V → ℝ) :
    energy A (f + A *ᵥ f) ≤ 4 * (normSq f - normSq (A *ᵥ f)) := by
  let w (x y : V) := A x y * ((A *ᵥ f) x - f y) ^ 2
  have point (x y : V) :
      A x y * ((f + A *ᵥ f) x - (f + A *ᵥ f) y) ^ 2 ≤ 2 * w x y + 2 * w y x := by
    simp only [w, Pi.add_apply]
    rw [h.flip y x]
    have basic : (f x + (A *ᵥ f) x - (f y + (A *ᵥ f) y)) ^ 2 ≤
        2 * ((A *ᵥ f) x - f y) ^ 2 + 2 * ((A *ᵥ f) y - f x) ^ 2 := by
      linarith only [sq_nonneg ((A *ᵥ f) x - f y + ((A *ᵥ f) y - f x))]
    linarith only [mul_le_mul_of_nonneg_left basic (h.nn x y)]
  refine (sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => point x y))).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun x y => w y x)]
  have l : ∑ x, ∑ y, w x y ≤ normSq f - normSq (A *ᵥ f) := h.loss f
  linarith only [l]

end Kernel

namespace JumpData

variable {S : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p : ℝ} (h : JumpData S M R K good σ t δ b p)

include h

theorem matching : Kernel M := ⟨h.match_nn, h.match_sym, h.match_le⟩

theorem original : Kernel (R + K) := by
  refine ⟨fun x y => add_nonneg (h.real_nn x y) (h.short_nn x y), ?_, fun x => ?_⟩
  · rw [transpose_add, h.real_sym, h.short_sym]
  · simpa only [Matrix.add_apply, sum_add_distrib] using h.upper x

theorem reduced : Kernel (damped R K σ t) :=
  ⟨h.estimates.jump_nonneg, h.jump_sym, fun x =>
    (le_add_of_nonneg_left (h.estimates.stop_nonneg x)).trans (h.row x).2⟩

theorem reduced_le (x y : V) : damped R K σ t x y ≤ (R + K) x y :=
  add_le_add (mul_le_of_le_one_left (h.real_nn x y) (sub_le_self 1 h.stop_pos.le))
    (mul_le_of_le_one_left (h.short_nn x y)
      (sub_le_self 1 (mul_nonneg h.stop_pos.le h.factor_nn)))

theorem step_loss {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    normSq (M *ᵥ (damped R K σ t *ᵥ f)) ≤ normSq ((R + K) *ᵥ f) := by
  refine (h.matching.contraction _).trans (sum_le_sum ?_)
  intro x _
  apply pow_le_pow_left₀ (h.reduced.positive hf x)
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h.reduced_le x y) (hf y)

end JumpData

end TotalColoring.StoppedWalk
