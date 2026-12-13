import TotalColoring.ReturnLossPower

/-! Section 7, Step 3. A jump changes a test vector little after
two steps if its squared norm loses little in the first step. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V]

theorem weighted_dot (g f : V → ℝ) (s t : ℝ) :
    4 * s * t * (g ⬝ᵥ f) ≤ s ^ 2 * normSq g + 4 * t ^ 2 * normSq f := by
  rw [dotProduct, normSq, normSq, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun y _ => by linarith only [sq_nonneg (s * g y - 2 * t * f y)]

theorem normSq_dot (g : V → ℝ) : normSq g = g ⬝ᵥ g := by
  simp only [normSq, dotProduct, sq]

namespace Kernel

variable {A M : Matrix V V ℝ} (hA : Kernel A) (hM : Kernel M)

include hA

theorem self_adjoint (g f : V → ℝ) : g ⬝ᵥ (A *ᵥ f) = (A *ᵥ g) ⬝ᵥ f := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.sym]

include hM

theorem pair_contraction (g : V → ℝ) : normSq (M *ᵥ A *ᵥ g) ≤ normSq g :=
  (hM.contraction _).trans (hA.contraction g)

theorem pair_loss (g : V → ℝ) :
    normSq (g - A *ᵥ A *ᵥ g) ≤ normSq g - normSq (M *ᵥ A *ᵥ g) := by
  have expand : normSq (g - A *ᵥ A *ᵥ g) =
      normSq g - 2 * normSq (A *ᵥ g) + normSq (A *ᵥ A *ᵥ g) := by
    rw [normSq_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (A *ᵥ A *ᵥ g) g, hA.self_adjoint, ← normSq_dot, ← normSq_dot,
      ← normSq_dot]
    ring
  linarith only [expand, hA.contraction (A *ᵥ g), hM.contraction (A *ᵥ g)]

variable [DecidableEq V]

theorem pair_loss_power (g : V → ℝ) (k : ℕ) :
    normSq ((A ^ (2 * k)) *ᵥ g - (A ^ (2 * (k + 1))) *ᵥ g) ≤
      normSq g - normSq (M *ᵥ A *ᵥ g) := by
  rw [Nat.mul_succ, pow_add, ← mulVec_mulVec, sq A, ← mulVec_mulVec, ← mulVec_sub]
  exact ((hA.power _).contraction _).trans (hA.pair_loss hM g)

end Kernel
end TotalColoring.StoppedWalk
