import TotalColoring.SelectionLocalSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A coordinate form of the asymmetric local lemma. The sum of
event weights seen by any one sign bounds the product cost charged
to each coordinate of a test. -/

namespace TotalColoring.Divide

open Finset Selection
open scoped Classical
noncomputable section

private theorem reserve {w : ℝ} (nn : 0 ≤ w) (small : w ≤ 1 / 2) :
    Real.exp (-(2 * w)) ≤ 1 - w := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (show 1 ≤ (1 - w) * (2 * w + 1) by nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))

private theorem product_bound {I : Type} (w : I → ℝ)
    (rangeW : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 2) (K : Finset I) :
    (∏ j ∈ K, Real.exp (-(2 * w j))) ≤ ∏ j ∈ K, (1 - w j) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert j K hj ih =>
    rw [prod_insert hj, prod_insert hj]
    exact mul_le_mul (reserve (rangeW j).1 (rangeW j).2) ih
      (prod_nonneg fun _ _ => (Real.exp_pos _).le) (by linarith only [(rangeW j).2])

variable {I B : Type} [DecidableEq I] [Fintype B] [DecidableEq B]

theorem weighted_avoidance (D : Source B Bool) (all : Finset I) (U : I → Finset B)
    (E : I → (B → Bool) → Prop) (w : I → ℝ) (c : ℝ)
    (rangeW : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 2)
    (loc : ∀ i, Depends (U i) (E i))
    (charge : ∀ b, ∑ i ∈ all.filter (fun i => b ∈ U i), w i ≤ c)
    (risk : ∀ i ∈ all, D.law.prob (E i) ≤
      w i * Real.exp (-(2 * ((U i).card * c)))) :
    ∃ x : B → Bool, ∀ i ∈ all, ¬E i x := by
  suffices ∃ x ∈ D.law.outcomes, 0 < D.law.mass x ∧ avoids E all x by
    obtain ⟨x, _, _, good⟩ := this
    exact ⟨x, good⟩
  refine D.law.local_lemma E all (Source.dependencies all U) w
    (fun i _ => ⟨(rangeW i).1, (rangeW i).2.trans_lt (by norm_num)⟩) ?_ ?_
  · intro i hi K sub inc
    have ch : ∑ j ∈ K, w j ≤ (U i).card * c := by
      refine row_cover K (U i) (fun b => all.filter fun j => b ∈ U j) w
        (fun j => (rangeW j).1) ?_ (fun b _ => charge b)
      intro j hj
      obtain ⟨b, hb, hit⟩ := not_disjoint_iff.mp (mem_filter.mp (sub hj)).2
      exact ⟨b, hb, mem_filter.mpr ⟨inc hj, hit⟩⟩
    refine (risk i hi).trans (mul_le_mul_of_nonneg_left ?_ (rangeW i).1)
    calc
      _ ≤ Real.exp (-(2 * ∑ j ∈ K, w j)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ch (by norm_num)))
      _ = ∏ j ∈ K, Real.exp (-(2 * w j)) := by
        rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
      _ ≤ _ := product_bound w rangeW K
  · intro i _ S sub out hd
    refine (D.independent_avoids U E loc i S ?_).le
    intro j hj
    by_contra h
    exact disjoint_left.mp hd hj (mem_filter.mpr
      ⟨mem_erase.mpr ⟨fun he => out (he ▸ hj), sub hj⟩, h⟩)

end
end TotalColoring.Divide
