import MultiRestore.Directed

/-! A common event for a stage, independent of the number of copies. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical

def CanChoose (p d : ℕ) (C : ℝ) : Prop :=
  ∀ {V E J : Type} [Fintype V] [Fintype E] [DecidableEq J]
        (R : Finset V) (S : V → Finset E) (m : V → ℕ) (b : ℝ), 0 < b →
      (∀ x, x ∉ R → m x = 0) →
      (∀ x ∈ R, b + m x ≤ ((S x).card : ℝ)) → (∀ x, m x ≤ d) →
      ∀ (tests : Finset J) (touch : J → Finset V) (w : J → V → E → Prop) (a : J → ℝ),
      (∀ j ∈ tests, (touch j).card ≤ d^p) →
      (∀ x, (tests.filter fun j => x ∈ touch j).card ≤ d^p) →
      (∀ j ∈ tests, Reads S (w j) (touch j)) →
      (∀ j ∈ tests, expected S m b (w j) ≤ a j) → (∀ j ∈ tests, a j ≤ C*d) →
      ∃ Q : V → Finset E, (∀ x, Q x ⊆ S x ∧ (Q x).card = m x) ∧
        ∀ j ∈ tests, (tally Q (w j) : ℝ) ≤ a j + err d

theorem can_choose (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, CanChoose p d C :=
  directed p C cp

end MultiTotal.Restore
