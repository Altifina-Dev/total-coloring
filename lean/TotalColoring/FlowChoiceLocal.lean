import TotalColoring.SelectionLocalSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset

/-! Group all forbidden specifications on the same variable set
into one event. The local lemma is charged once per coordinate. -/

namespace TotalColoring.FlowChoice

open Finset Selection
open scoped Classical

private theorem product_reserve {J : Type} (w : J → ℝ) (K : Finset J)
    (rangeW : ∀ i ∈ K, 0 ≤ w i ∧ w i ≤ 1 / 4) :
    Real.exp (-(2 * ∑ i ∈ K, w i)) ≤ ∏ i ∈ K, (1 - w i) := by
  have reserve (i : J) (hi : i ∈ K) : Real.exp (-(2 * w i)) ≤ 1 - w i := by
    obtain ⟨nn, small⟩ := rangeW i hi
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    exact le_trans (show 1 ≤ (1 - w i) * (2 * w i + 1) by nlinarith)
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith only [small]))
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) reserve

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (D : Source I A) (E : Finset I → (I → A) → Prop)

noncomputable def price (S : Finset I) := 2 ^ S.card * D.law.prob (E S)

theorem price_nn (S : Finset I) : 0 ≤ price D E S :=
  mul_nonneg (by positivity) (D.law.prob_nonneg _)

def row (i : I) := (univ : Finset (Finset I)).filter (fun S => i ∈ S)

theorem coordinate_avoid (loc : ∀ S, Depends S (E S))
    (budget : ∀ i, ∑ S ∈ row i, price D E S ≤ 1 / 4) :
    ∃ x : I → A, (∀ i, 0 < D.atom i (x i)) ∧ ∀ S : Finset I, S.Nonempty → ¬ E S x := by
  let all := (univ : Finset (Finset I)).filter (fun S => S.Nonempty)
  let w := price D E
  have rangeW (S) (hs : S ∈ all) : 0 ≤ w S ∧ w S ≤ 1 / 4 := by
    obtain ⟨i, hi⟩ := (mem_filter.mp hs).2
    exact ⟨price_nn D E S, (single_le_sum (f := w) (fun T _ => price_nn D E T)
      (show S ∈ row i from mem_filter.mpr ⟨mem_univ _, hi⟩)).trans (budget i)⟩
  suffices ∃ x ∈ D.law.outcomes, 0 < D.law.mass x ∧ avoids E all x by
    obtain ⟨x, _, pos, good⟩ := this
    refine ⟨x, fun i => ?_, fun S hs => good S (mem_filter.mpr ⟨mem_univ _, hs⟩)⟩
    exact (D.nonneg _ _).lt_of_ne (fun eq =>
      pos.ne' (prod_eq_zero (mem_univ i) eq.symm))
  refine D.law.local_lemma E all (Source.dependencies all id) w
    (fun S hs => ⟨(rangeW S hs).1, (rangeW S hs).2.trans_lt (by norm_num)⟩) ?_ ?_
  · intro S _ K sub inc
    have total : ∑ T ∈ K, w T ≤ S.card * (1 / 4 : ℝ) := by
      refine row_cover K S row w (price_nn D E) ?_ (fun i _ => budget i)
      intro T ht
      obtain ⟨i, hi, hit⟩ := not_disjoint_iff.mp (mem_filter.mp (sub ht)).2
      exact ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
    have exp_le : Real.exp (2 * ∑ T ∈ K, w T) ≤ 2 ^ S.card := by
      have half : Real.exp (1 / 2) ≤ 2 :=
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
          (by norm_num)
      calc
        _ ≤ Real.exp (S.card * (1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [total])
        _ = _ := Real.exp_nat_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le half _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (product_reserve w K (fun T ht => rangeW T (inc ht))) (price_nn D E S))
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right exp_le (D.law.prob_nonneg _)
  · intro S _ T sub out hd
    refine (D.independent_avoids id E loc S T ?_).le
    intro U hu
    by_contra bad
    exact disjoint_left.mp hd hu (mem_filter.mpr
      ⟨mem_erase.mpr ⟨fun eq => out (eq ▸ hu), sub hu⟩, bad⟩)

end TotalColoring.FlowChoice
