import MultiTotal.Edmonds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Auxiliary edges in Lemma 14.4. Keep both orientations of every
nonzero auxiliary pair, each with half its weight. Distinct original
edge names and the two auxiliary names remain separate in the law. -/

namespace MultiTotal.Distribution

open Finset TotalColoring.Edmonds
open scoped Classical
open private MultiTotal.Graph.weighted_degree from MultiTotal.Edmonds
noncomputable section

variable {V E : Type}

abbrev AugEdge (a : V → V → ℝ) := {p : V × V // p.1 ≠ p.2 ∧ a p.1 p.2 ≠ 0}

def aug (G : Graph V E) (a : V → V → ℝ) : Graph V (E ⊕ AugEdge a) where
  a := Sum.elim G.a (fun p => p.val.1)
  b := Sum.elim G.b (fun p => p.val.2)
  ne := by
    rintro (e | p)
    · exact G.ne e
    · exact p.property.1

def augWeight (w : E → ℝ) (a : V → V → ℝ) : E ⊕ AugEdge a → ℝ
  | .inl e => w e
  | .inr p => a p.val.1 p.val.2 / 2

variable [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (w : E → ℝ) (a : V → V → ℝ)

/-- The oriented auxiliary cut has the prescribed unoriented weight. -/
theorem aug_boundary (sym : ∀ x y, a x y = a y x) (S : Finset V) :
    (∑ e ∈ (aug G a).boundary S, augWeight w a e) =
      (∑ e ∈ G.boundary S, w e) + ∑ x ∈ S, ∑ y ∈ univ \ S, a x y := by
  let B (p : V × V) := if ¬ (p.1 ∈ S ↔ p.2 ∈ S) then a p.1 p.2 / 2 else 0
  let Q := univ.filter fun p : V × V => p.1 ≠ p.2 ∧ a p.1 p.2 ≠ 0
  have all : (∑ p : AugEdge a, B p.val) = ∑ p : V × V, B p := by
    refine (sum_subtype (p := fun p : V × V => p.1 ≠ p.2 ∧ a p.1 p.2 ≠ 0)
      Q (fun _ => by simp [Q]) B).symm.trans ?_
    apply sum_subset (subset_univ Q)
    rintro ⟨x, y⟩ _ h
    by_cases eq : x = y
    · simp [B, eq]
    have zero : a x y = 0 := by
      by_contra ne
      exact h (mem_filter.mpr ⟨mem_univ _, eq, ne⟩)
    simp [B, zero]
  let C (x y : V) := if x ∈ S then if y ∉ S then a x y else 0 else 0
  have pair (x y) : B (x,y) = (C x y + C y x) / 2 := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [B, C, hx, hy, sym y x]
  have first (x) : (∑ y, C x y) = if x ∈ S then ∑ y ∈ univ \ S, a x y else 0 := by
    by_cases hx : x ∈ S
    · simp only [C, hx, ite_true, sdiff_eq_filter, sum_filter]
    · simp [C, hx]
  have total : (∑ x, ∑ y, C x y) = ∑ x ∈ S, ∑ y ∈ univ \ S, a x y := by
    simp_rw [first]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [Graph.boundary, sum_filter, Fintype.sum_sum_type, Graph.boundary, sum_filter]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun e _ => ?_
    by_cases h : G.a e ∈ S ↔ G.b e ∈ S <;> simp [aug, augWeight, h]
  · have aux : (∑ p : AugEdge a, B p.val) = ∑ x ∈ S, ∑ y ∈ univ \ S, a x y := by
      rw [all, Fintype.sum_prod_type]
      simp only [pair, ← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun x y => C y x), total]
      ring
    refine Eq.trans ?_ aux
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.val.1 ∈ S ↔ p.val.2 ∈ S <;> simp [aug, augWeight, B, h]

theorem aug_degree (sym : ∀ x y, a x y = a y x) (diag : ∀ x, a x x = 0) (x : V) :
    (∑ e ∈ (aug G a).star univ x, augWeight w a e) =
      (∑ e ∈ G.star univ x, w e) + ∑ y, a x y := by
  have eq := aug_boundary G w a sym {x}
  rw [← (aug G a).edmonds_cross, (aug G a).edmonds_unit, ← G.edmonds_cross,
    G.edmonds_unit, sum_singleton] at eq
  rw [eq]
  have add := sum_sdiff (subset_univ ({x} : Finset V)) (f := a x)
  rw [sum_singleton, diag, add_zero] at add
  rw [add]

theorem augmented_law [DecidableEq E] (miss : V → ℝ)
    (wn : ∀ e, 0 ≤ w e) (an : ∀ x y, 0 ≤ a x y)
    (sym : ∀ x y, a x y = a y x) (diag : ∀ x, a x x = 0)
    (mn : ∀ x, 0 ≤ miss x)
    (degree : ∀ x, (∑ e ∈ G.star univ x, w e) + (∑ y, a x y) + miss x = 1)
    (cuts : ∀ S : Finset V, Odd S.card →
      1 ≤ (∑ e ∈ G.boundary S, w e) + (∑ x ∈ S, ∑ y ∈ univ \ S, a x y) + ∑ x ∈ S, miss x) :
    ∃ p : Finset (E ⊕ AugEdge a) → ℝ, Marginals (augWeight w a) p ∧
      (∀ M, 0 < p M → (aug G a).Matching M) ∧
      ∀ x, (∑ M, if (aug G a).star M x = ∅ then p M else 0) = miss x := by
  let H := aug G a
  let b := augWeight w a
  have nn : ∀ e, 0 ≤ b e := by
    rintro (e | p)
    · exact wn e
    · exact div_nonneg (an _ _) (by norm_num)
  have unit (x : V) : (∑ e ∈ H.star univ x, b e) + miss x = 1 := by
    unfold H b
    rw [aug_degree G w a sym diag, degree]
  have cap (x : V) : (∑ e ∈ H.star univ x, b e) ≤ 1 := by
    linarith only [unit x, mn x]
  have odd (S : Finset V) (hs : Odd S.card) :
      ∑ e ∈ H.inside S, b e ≤ ((S.card : ℝ) - 1) / 2 := by
    have budget : 1 ≤ (∑ e ∈ H.boundary S, b e) + ∑ x ∈ S, miss x := by
      unfold H b
      rw [aug_boundary G w a sym]
      exact cuts S hs
    have sum := sum_congr (s₁ := S) rfl (fun x _ => unit x)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at sum
    have balance := MultiTotal.Graph.weighted_degree H b S
    rw [H.edmonds_cross, wt] at balance
    linarith only [sum, balance, budget]
  obtain ⟨p, marg, supp, exactMiss⟩ := H.edmonds b nn cap odd
  refine ⟨p, marg, supp, fun x => ?_⟩
  rw [exactMiss]
  linarith only [unit x]

end
end MultiTotal.Distribution
