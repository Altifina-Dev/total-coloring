import TotalColoring.RestoreIncoming
import TotalColoring.RestoreSelect

/-! Include all incoming choices at each vertex test, alongside
special tests for boundary edges. -/

namespace TotalColoring.Restore

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p d : ℕ} {u b C : ℝ} {q : V → ℕ} {A : Finset (Finset V)}
    {B : Finset (Finset (V × V))}

theorem incoming_budget (pos : 0 < b)
    (bound : ∀ y, ∑ x ∈ G.neighborFinset y, (q x : ℝ) ≤ u * b) (S : Finset V) :
    budget q b (incoming G S) ≤ (S.card : ℝ) * u := by
  rw [incoming_sum, div_le_iff₀ pos, mul_assoc]
  exact (sum_le_sum (s := S) (fun y _ => bound y)).trans_eq (by rw [sum_const, nsmul_eq_mul])

structure Controlled (A : Finset (Finset V)) (B : Finset (Finset (V × V)))
    (d p : ℕ) (u b C : ℝ) (q : V → ℕ) : Prop where
  low : ∀ x, G.degree x ≤ d
  size : ∀ S ∈ A, S.card ≤ d ^ 2
  few : ∀ y, (A.filter fun S => y ∈ S).card ≤ d ^ p
  row : ∀ y, ∑ x ∈ G.neighborFinset y, (q x : ℝ) ≤ u * b
  cap : ∀ S ∈ A, (S.card : ℝ) * u ≤ C * d
  size' : ∀ T ∈ B, T.card ≤ d ^ p
  few' : ∀ x, (B.filter fun T => x ∈ owners T).card ≤ d ^ p
  cap' : ∀ T ∈ B, budget q b T ≤ C * d

variable {G}

def tests (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset (Finset V))
    (B : Finset (Finset (V × V))) := A.image (incoming G) ∪ B

theorem Controlled.bounds (h : Controlled G A B d p u b C q) (two : 2 ≤ d) (pos : 0 < b) :
    (∀ T ∈ tests G A B, T.card ≤ d ^ (p + 3)) ∧
    (∀ x, ((tests G A B).filter fun T => x ∈ owners T).card ≤ d ^ (p + 3)) ∧
    ∀ T ∈ tests G A B, budget q b T ≤ C * d := by
  have large {i j : ℕ} (h : i ≤ j) : d ^ i ≤ d ^ j := Nat.pow_le_pow_right (by omega) h
  refine ⟨?_, ?_, ?_⟩
  · intro T ht
    rcases mem_union.mp ht with inside | other
    · obtain ⟨S, hs, rfl⟩ := mem_image.mp inside
      refine (incoming_card G S h.low).trans ((Nat.mul_le_mul_right _ (h.size S hs)).trans ?_)
      rw [← pow_succ]
      exact large (by omega)
    · exact (h.size' T other).trans (large (by omega))
  · intro x
    rw [tests, filter_union]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (incoming_readers G h.low A h.few x) (h.few' x)).trans
    calc
      _ = d ^ p * (d + 1) := by ring
      _ ≤ d ^ p * d ^ 3 := Nat.mul_le_mul_left _ (by
        have aux : d * 2 ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ two
        exact (show d + 1 ≤ d ^ 2 by omega).trans (large (by decide)))
      _ = _ := (pow_add _ _ _).symm
  · intro T ht
    rcases mem_union.mp ht with inside | other
    · obtain ⟨S, hs, rfl⟩ := mem_image.mp inside
      exact (incoming_budget G pos h.row S).trans (h.cap S hs)
    · exact h.cap' T other

end
end TotalColoring.Restore
