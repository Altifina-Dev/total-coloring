import TotalColoring.FlowChoicePair
import TotalColoring.FlowChoiceTest

/-! Section 7, Step 4. Simultaneously avoid all conflicts and
respect every hit count. For each variable the incidence bound
only counts tests hit by the particular outcome under consideration. -/

namespace TotalColoring.FlowChoice

open Finset Selection
open scoped Classical

variable {I A T : Type} [DecidableEq I] (C : I → A → I → A → Prop)
    (H : T → I → A → Prop) (k : T → ℕ)

def bad (S : Finset I) (x : I → A) : Prop :=
  clash C S x ∨ ∃ r, excess (H r) (k r) S x

theorem bad_local (S : Finset I) : Depends S (bad C H k S) := by
  intro x y he
  exact or_congr (clash_local C S x y he)
    (exists_congr fun r => excess_local (H r) (k r) S x y he)

variable [Fintype I] [Fintype A] [Fintype T] (D : Source I A)

theorem bad_charge (S : Finset I) :
    price D (bad C H k) S ≤ price D (clash C) S + ∑ r, price D (excess (H r) (k r)) S := by
  let F (x : I → A) := ∃ r, excess (H r) (k r) S x
  have cover : D.law.prob F ≤ ∑ r, D.law.prob (excess (H r) (k r) S) := by
    apply D.law.finite_cover
    rintro x ⟨r, hr⟩
    exact ⟨r, mem_univ _, hr⟩
  unfold price
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add le_rfl cover)) (by positivity)
  unfold Law.prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  change @ite ℝ (clash C S x ∨ F x) (Classical.propDecidable _) (D.law.mass x) 0 ≤ _
  by_cases first : clash C S x <;> by_cases other : F x <;>
    simp [first, other, D.law.nonneg x hx]

variable (w : T → ℝ)

omit [DecidableEq I] [Fintype I] in
theorem test_charge (i : I) :
    ∑ r, 2 * chance D i (H r i) * w r =
      2 * ∑ a, D.atom i a * ∑ r, if H r i a then w r else 0 := by
  simp only [chance, sum_mul, mul_sum, ite_mul, mul_ite, mul_zero, zero_mul, mul_assoc]
  rw [sum_comm]

theorem select (D : Source I A) (C : I → A → I → A → Prop)
    (H : T → I → A → Prop) (k : T → ℕ) {p : ℝ} (t w : T → ℝ)
    (sym : ∀ i a j b, C i a j b → C j b i a)
    (pairs : ∀ i a, 0 < D.atom i a → ∑ j ∈ univ.erase i, chance D j (C i a j) ≤ p)
    (mean : ∀ r, ∑ i, chance D i (H r i) ≤ t r)
    (cost : ∀ r, (2 * t r) ^ k r / (k r).factorial ≤ w r)
    (budget : ∀ i a, 0 < D.atom i a →
      4 * p + 2 * (∑ r, if H r i a then w r else 0) ≤ 1 / 4) :
    ∃ x : I → A, (∀ i, 0 < D.atom i (x i)) ∧ (∀ i j, i ≠ j → ¬ C i (x i) j (x j)) ∧
      ∀ r, (univ.filter fun i => H r i (x i)).card ≤ k r := by
  have bound (i : I) : ∑ S ∈ row i, price D (bad C H k) S ≤ 1 / 4 := by
    refine (sum_le_sum (s := row i) fun S _ => bad_charge C H k D S).trans ?_
    rw [sum_add_distrib, sum_comm (s := row i)]
    refine (add_le_add (clash_cost C sym D i (pairs i))
      (sum_le_sum fun r _ => excess_cost (H r) (k r) D i (mean r) (cost r))).trans ?_
    rw [test_charge]
    have avg := avg_bound D i (fun a => ∑ r, if H r i a then w r else 0)
      (p := (1 / 4 - 4 * p) / 2) (fun a ha => by linarith only [budget i a ha])
    linarith only [avg]
  obtain ⟨x, pos, safe⟩ := coordinate_avoid D _ (bad_local C H k) bound
  refine ⟨x, pos, ?_, ?_⟩
  · intro i j ne hit
    exact safe {i, j} ⟨i, mem_insert_self _ _⟩ (.inl ⟨i, j, ne, rfl, hit⟩)
  · intro r
    exact test_count (H r) (k r) x fun S hs hit => safe S hs (.inr ⟨r, hit⟩)

end TotalColoring.FlowChoice
