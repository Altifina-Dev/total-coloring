import MultiSplit.Vertex
import MultiSplit.Plan

/-! The modified signed sum of Lemma 14.2. The reserved edges make
no contribution. After subtraction of the required proportion, the
high-vertex terms cancel because their degrees are exact. -/

namespace MultiTotal.Division.Plan

open Finset
open scoped Classical

variable {V E J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq J]
    {G : Graph V E} {p : ℕ} (P : Plan G J p)

private theorem modified_sum {B Z : Finset E}
    (dis : Disjoint Z (P.saved B)) (split : B = Z ∪ P.saved B) (i : J) :
    (∑ e ∈ Z, vertexWeight G P.X P.W P.cell P.side P.lab (.inr (.inr i)) e) =
      ∑ x, vertexSign P.W P.cell P.side i x * (G.star B x).card := by
  have zero : ∑ e ∈ P.saved B, vertexWeight G P.X P.W P.cell P.side P.lab
      (.inr (.inr i)) e = 0 := by
    refine sum_eq_zero fun e he => ?_
    obtain ⟨ends, hu, _, hv, same, sign, _⟩ := P.reserve e (mem_inter.mp he).2
    exact vertex_cancel G P.X P.W P.cell P.side P.lab ends hu hv same sign i
  rw [← vertex_signed G P.X P.W P.cell P.side P.lab B i]
  conv_rhs => rw [split, sum_union dis, zero, add_zero]

variable {A U D : Finset E} {k m : ℕ} (kp : 0 < k)
    (reg : ∀ x ∈ P.W, (G.star A x).card = k)
    (regU : ∀ x ∈ P.W, (G.star U x).card = m)
    (sub : D ⊆ P.rest A) (kept : U = D ∪ P.saved U) (usub : U ⊆ A)

include kp reg regU sub kept usub

theorem signed_difference (i : J) :
    P.signed U i - ((m : ℝ) / k) * P.signed A i =
      (∑ e ∈ D, vertexWeight G P.X P.W P.cell P.side P.lab (.inr (.inr i)) e) -
        ((m : ℝ) / k) * ∑ e ∈ P.rest A,
          vertexWeight G P.X P.W P.cell P.side P.lab (.inr (.inr i)) e := by
  have small : P.saved U ⊆ P.saved A := inter_subset_inter usub (Subset.refl _)
  have dis : Disjoint D (P.saved U) := sdiff_disjoint.mono sub small
  have split : A = P.rest A ∪ P.saved A := (sdiff_union_of_subset inter_subset_left).symm
  rw [P.modified_sum dis kept, P.modified_sum (Z := P.rest A) sdiff_disjoint split, signed, signed,
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ P.W
  · have eq : (m : ℝ) / k * k = m := div_mul_cancel₀ _ (by positivity)
    simp only [hx, not_true_eq_false, false_and, ite_false, regU x hx, reg x hx,
      sub_self, mul_left_comm ((m : ℝ) / k), eq, mul_zero]
  · by_cases hi : P.cell x = some i <;> simp [vertexSign, hx, hi]

theorem signed_conclusion
    (near : ∀ i, |(∑ e ∈ D, vertexWeight G P.X P.W P.cell P.side P.lab (.inr (.inr i)) e) -
      ((m : ℝ) / k) * ∑ e ∈ P.rest A,
        vertexWeight G P.X P.W P.cell P.side P.lab (.inr (.inr i)) e| ≤ a₀ p) :
    ∀ i, |P.signed U i - ((m : ℝ) / k) * P.signed A i| ≤ a₀ p := by
  intro i
  rw [P.signed_difference kp reg regU sub kept usub]
  exact near i

end MultiTotal.Division.Plan
