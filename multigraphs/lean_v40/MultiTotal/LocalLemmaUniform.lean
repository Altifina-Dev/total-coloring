import MultiTotal.LocalLemma
import Mathlib.Algebra.Order.Ring.Pow

/-! The uniform estimate following Lemma 2.5. -/

namespace MultiTotal.Probability

open Finset

/-- Bernoulli's inequality supplies the product budget at weight 2p. -/
theorem uniform_budget {p : ℝ} {d n : ℕ} (hp : 0 ≤ p) (small : 2 * p < 1)
    (cost : 2 * p * d ≤ 1 / 2) (nd : n ≤ d) :
    p ≤ 2 * p * (1 - 2 * p) ^ n := by
  have lower : (1 / 2 : ℝ) ≤ (1 - 2 * p) ^ n := by
    have le : 2 * p * n ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr nd) (by linarith)).trans cost
    have bern := one_add_mul_le_pow (a := -(2 * p)) (by linarith) n
    rw [← sub_eq_add_neg] at bern
    linarith only [bern, le]
  calc
    p = 2 * p * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by linarith)

/-- A common probability bound and a common bound for the sizes of the
exceptional sets suffice, still without any symmetry requirement. -/
theorem uniform {Ω I : Type*} (P : Probability Ω) (E : I → Set Ω)
    (J : Finset I) (Γ : I → Finset I) {p : ℝ} {d : ℕ}
    (meas : ∀ i ∈ J, P.event (E i))
    (dep : ∀ i ∈ J, ∀ j ∈ Γ i, j ∈ J ∧ j ≠ i)
    (outside : ∀ i ∈ J, ∀ S ⊆ J, i ∉ S → Disjoint S (Γ i) →
      0 < P.prob (avoid E S) → P.given (E i) (avoid E S) ≤ p)
    (degree : ∀ i ∈ J, (Γ i).card ≤ d)
    (hp : 0 ≤ p) (small : 2 * p < 1) (cost : 2 * p * d ≤ 1 / 2) :
    0 < P.prob (avoid E J) := by
  refine P.local_lemma E J Γ (fun _ => p) (fun _ => 2 * p)
    meas dep outside (fun _ _ => ⟨by linarith, small⟩) ?_
  intro i hi
  rw [prod_const]
  exact uniform_budget hp small cost (degree i hi)

end MultiTotal.Probability
