import TotalColoring.SelectionCovariance
import TotalColoring.SelectionMoment

/-! Efron–Stein for the finite product of path records. Exchange a
fixed set of coordinates between two independent runs. -/

namespace TotalColoring.Selection

open Finset
noncomputable section

namespace Law

variable {Ω : Type} (μ : Law Ω)

theorem avg_sub (f g : Ω → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_add (f g : Ω → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_mul (a : ℝ) (f : Ω → ℝ) :
    μ.avg (fun x => a * f x) = a * μ.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_const (a : ℝ) : μ.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem avg_le {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x hx)

theorem avg_sum {I : Type} (s : Finset I) (f : I → Ω → ℝ) :
    μ.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_tensor (f : Ω × Ω → ℝ) :
    (μ.tensor μ).avg f = μ.avg (fun x => μ.avg (fun y => f (x, y))) := by
  simp only [avg, tensor, sum_product, mul_sum, mul_assoc]

def variance (f : Ω → ℝ) := μ.avg (fun x => f x ^ 2) - μ.avg f ^ 2

end Law

namespace Source

variable {P A : Type} [DecidableEq P]

def flipOn (U : Finset P) (z : Copies P A) : Copies P A :=
  (fun p => if p ∈ U then z.2 p else z.1 p,
   fun p => if p ∈ U then z.1 p else z.2 p)

theorem twice (U : Finset P) : Function.Involutive (flipOn (A := A) U) := by
  intro z
  apply Prod.ext <;> funext p <;> by_cases hp : p ∈ U <;> simp [flipOn, hp]

theorem flip_disjoint (U W : Finset P) (away : Disjoint U W) (z : Copies P A) :
    flipOn U (flipOn W z) = flipOn (U ∪ W) z := by
  apply Prod.ext <;> funext p <;> by_cases hp : p ∈ U
  · simp [flipOn, hp, disjoint_left.mp away hp]
  · simp [flipOn, hp]
  · simp [flipOn, hp, disjoint_left.mp away hp]
  · simp [flipOn, hp]

variable [Fintype P] [Fintype A] (D : Source P A)

theorem flip_mass (U : Finset P) (z : Copies P A) :
    D.copies.mass (flipOn U z) = D.copies.mass z := by
  unfold copies Law.tensor law
  dsimp only
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ U <;> simp [flipOn, hp, mul_comm]

theorem flip_avg (U : Finset P) (f : Copies P A → ℝ) :
    D.copies.avg (fun z => f (flipOn U z)) = D.copies.avg f := by
  have hall (z : Copies P A) : z ∈ D.copies.outcomes := by simp [copies, Law.tensor, law]
  unfold Law.avg
  apply sum_bij' (fun z _ => flipOn U z) (fun z _ => flipOn U z)
    (fun _ _ => hall _) (fun _ _ => hall _) (fun _ _ => twice U _)
    (fun _ _ => twice U _)
  intro z _
  rw [flip_mass]

variable (f : (P → A) → ℝ)

def potential (U : Finset P) :=
  D.copies.avg (fun z => f z.1 * (f z.1 - f (flipOn U z).1))

def change (p : P) (z : Copies P A) := f z.1 - f (flipOn {p} z).1

theorem initial : D.potential f ∅ = 0 := by
  have eq (z : Copies P A) : (flipOn ∅ z).1 = z.1 := by funext p; simp [flipOn]
  simp only [potential, eq, sub_self, mul_zero, Law.avg_const]

theorem final_potential : D.potential f univ = D.law.variance f := by
  have eq (z : Copies P A) : (flipOn univ z).1 = z.2 := by funext p; simp [flipOn]
  unfold potential copies
  rw [Law.avg_tensor]
  simp only [eq, Law.avg_mul, Law.avg_sub, Law.avg_const, Law.variance]
  rw [show (fun x => f x * (f x - D.law.avg f)) =
      (fun x => f x ^ 2 - D.law.avg f * f x) by funext x; ring, Law.avg_sub, Law.avg_mul, sq]

end Source
end
end TotalColoring.Selection
