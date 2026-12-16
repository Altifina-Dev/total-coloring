import MultiSplit.FlowSelect

/-!
Give all names from one source the same fractional weight. Rounding
preserves the integral source totals and rounds both the destination
totals and their cell totals within one unit.
-/

namespace MultiTotal.Prepare

open Finset Factor Division
open scoped Classical

private theorem incoming {E T : Type} [DecidableEq E] {A F : Finset E}
    (sub : F ⊆ A) (b : E → T) (w : E → ℝ) {R : ℝ}
    (nn : ∀ e ∈ A, 0 ≤ w e) (cap : ∀ e ∈ A, w e ≤ R)
    (h : Rows A b w (fun e => if e ∈ F then 1 else 0)) (y : T) :
    ((row b F y).card : ℝ) ≤ R * (row b A y).card + 1 := by
  have err := (abs_lt.mp (h.error nn y)).2
  rw [count_rows sub] at err
  have bound : ∑ e ∈ row b A y, w e ≤ R * (row b A y).card := by
    calc
      _ ≤ ∑ _e ∈ row b A y, R := sum_le_sum fun e he => cap e (filter_subset _ _ he)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  linarith only [err,bound]

theorem quota {V E I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (A : Finset E) (a b : E → V) (cell : V → I) (need : V → ℕ) (R : ℝ)
    (early : ∀ x, need x ≤ (row a A x).card)
    (frac : ∀ x, (need x : ℝ) ≤ R * (row a A x).card) (nn : 0 ≤ R) :
    ∃ F ⊆ A, (∀ x, (row a F x).card = need x) ∧
      (∀ y, ((row b F y).card : ℝ) ≤ R * (row b A y).card + 1) ∧
      ∀ i, ((row (cell ∘ b) F i).card : ℝ) ≤ R * (row (cell ∘ b) A i).card + 1 := by
  let w (e : E) := (need (a e) : ℝ) / (row a A (a e)).card
  have nonneg (e : E) (_he : e ∈ A) : 0 ≤ w e := by unfold w; positivity
  have ratio (x : V) {t : ℝ} (pos : 0 ≤ t) (h : (need x : ℝ) ≤ t * (row a A x).card) :
      (need x : ℝ) / (row a A x).card ≤ t := by
    by_cases zero : (row a A x).card = 0
    · rw [zero,Nat.cast_zero,div_zero]
      exact pos
    have hp : (0 : ℝ) < (row a A x).card := by exact_mod_cast Nat.pos_of_ne_zero zero
    exact (div_le_iff₀ hp).mpr h
  have cap (e : E) (_he : e ∈ A) : w e ≤ R := ratio (a e) nn (frac (a e))
  have one (e : E) (_he : e ∈ A) : w e ≤ 1 := by
    apply ratio (a e) zero_le_one
    rw [one_mul]
    exact Nat.cast_le.mpr (early (a e))
  have total (x : V) : (∑ e ∈ row a A x, w e) = (need x : ℝ) := by
    calc
      _ = ∑ _e ∈ row a A x, (need x : ℝ) / (row a A x).card := by
        refine sum_congr rfl fun e he => ?_
        simp only [row,mem_filter] at he
        unfold w
        rw [he.2]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        by_cases zero : (row a A x).card = 0
        · have empty := Nat.eq_zero_of_le_zero ((early x).trans_eq zero)
          simp [empty]
        exact div_mul_cancel₀ _ (by exact_mod_cast zero)
  obtain ⟨F,sub,left,right,_,group⟩ := select_rows A a b id cell w nonneg one
  refine ⟨F,sub,?_,incoming sub b w nonneg cap right,incoming sub _ w nonneg cap group⟩
  intro x
  rw [← count_rows sub]
  exact left.exact x (total x)

end MultiTotal.Prepare
