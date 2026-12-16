import MultiMain.StageDirected

/-! Only regular vertices make directed choices in Proposition 14.3.
Restrict the trials to these vertices and extend the answer by empty
sets. Both the expected counts and the chosen tallies are unchanged. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical

theorem directed (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E J : Type} [Fintype V] [Fintype E] [DecidableEq J]
        (R : Finset V) (S : V → Finset E) (m : V → ℕ) (b : ℝ), 0 < b →
      (∀ x, x ∉ R → m x = 0) →
      (∀ x ∈ R, b + m x ≤ ((S x).card : ℝ)) → (∀ x, m x ≤ d) →
      ∀ (tests : Finset J) (touch : J → Finset V) (w : J → V → E → Prop) (a : J → ℝ),
      (∀ j ∈ tests, (touch j).card ≤ d^p) →
      (∀ x, (tests.filter fun j => x ∈ touch j).card ≤ d^p) →
      (∀ j ∈ tests, Reads S (w j) (touch j)) →
      (∀ j ∈ tests, expected S m b (w j) ≤ a j) → (∀ j ∈ tests, a j ≤ C*d) →
      ∃ Q : V → Finset E, (∀ x, Q x ⊆ S x ∧ (Q x).card = m x) ∧
        ∀ j ∈ tests, (tally Q (w j) : ℝ) ≤ a j + err d := by
  obtain ⟨D,go⟩ := Stage.directed p C cp
  refine ⟨D,?_⟩
  intro d hd V E J _ _ _ R S m b bp off room small tests touch w a size load read mean cap
  let T (j : J) : Finset ↥R := (touch j).subtype fun x => x ∈ R
  have ts (j) (hj : j ∈ tests) : (T j).card ≤ d^p := by
    unfold T
    rw [card_subtype]
    exact (card_filter_le _ _).trans (size j hj)
  have tm (j) (hj : j ∈ tests) :
      expected (fun x : ↥R => S x.val) (fun x => m x.val) b (fun x => w j x.val) ≤ a j := by
    let f (x : V) := (m x : ℝ) / b * ((S x).filter (w j x)).card
    change (∑ x : ↥R, f x.val) ≤ a j
    rw [sum_coe_sort R f]
    refine le_trans (le_of_eq (sum_subset (subset_univ R) ?_)) (mean j hj)
    intro x _ hx
    simp [f,off x hx]
  obtain ⟨Q,choices,cost⟩ := go d hd (fun x : ↥R => S x.val) (fun x => m x.val) b bp
    (fun x => room _ x.property) (fun x => small _) tests T (fun j x => w j x.val) a ts
    (fun x => by simpa only [T,mem_subtype] using load x.val)
    (fun j hj x e he hit => mem_subtype.mpr (read j hj x.val e he hit)) tm cap
  let U (x : V) := if hx : x ∈ R then Q ⟨x,hx⟩ else ∅
  refine ⟨U,?_,?_⟩
  · intro x
    by_cases hx : x ∈ R
    · rw [show U x = Q ⟨x,hx⟩ from dite_eq_left hx]
      exact choices ⟨x,hx⟩
    · simp [U,hx,off x hx]
  intro j hj
  have eq : tally U (w j) = tally Q (fun x => w j x.val) := by
    unfold tally
    rw [← sum_subset (subset_univ R) (by intro x _ hx; simp [U,hx]),← sum_coe_sort]
    exact sum_congr rfl fun x _ => by simp [U,x.property]
  rw [eq]
  exact cost j hj

end MultiTotal.Restore
