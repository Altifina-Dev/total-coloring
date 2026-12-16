import MultiSplit.FlowSelect

/-! Restore each high vertex exactly. Control the representative
totals and the pair totals separately, and sum over membership patterns
to cover any prescribed class at a high vertex. -/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical

variable {E U V K : Type} {F C : Finset E}

private theorem selected_error [DecidableEq E] (sub : C ⊆ F) (a : E → U)
    (x : E → ℝ) (nn : ∀ e ∈ F, 0 ≤ x e)
    (h : Rows F a x (fun e => if e ∈ C then 1 else 0)) (i : U) :
    |((row a C i).card : ℝ) - ∑ e ∈ row a F i, x e| ≤ 1 := by
  rw [← count_rows sub]
  exact (h.error nn i).le

private theorem pair_error [DecidableEq E] (sub : C ⊆ F) (a : E → U) (b : E → V)
    (x : E → ℝ) (nn : ∀ e ∈ F, 0 ≤ x e)
    (h : Rows F (fun e => (a e,b e)) x (fun e => if e ∈ C then 1 else 0)) (i : U) (j : V) :
    |((row b (row a C i) j).card : ℝ) - ∑ e ∈ row b (row a F i) j, x e| ≤ 1 := by
  have eq (S : Finset E) : row (fun e => (a e,b e)) S (i,j) = row b (row a S i) j := by
    ext e
    simp only [row, mem_filter, Prod.mk.injEq, and_assoc]
  simpa only [eq] using selected_error sub _ x nn h (i,j)

private theorem grouped_error [DecidableEq K] (label : E → K) (x : E → ℝ)
    (near : ∀ k, |((row label C k).card : ℝ) - ∑ e ∈ row label F k, x e| ≤ 1)
    (D : Finset K) :
    |((C.filter fun e => label e ∈ D).card : ℝ) -
      ∑ e ∈ F.filter (fun e => label e ∈ D), x e| ≤ D.card := by
  have eq (S : Finset E) (k : K) : S.filter (fun e => label e = k) = row label S k := by
    ext e
    simp only [row, mem_filter]
  rw [← sum_card_fiberwise_eq_card_filter C D label, Nat.cast_sum,
    ← sum_fiberwise_eq_sum_filter F D label x, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ _k ∈ D, (1:ℝ)) ≤ D.card by simp)
  exact sum_le_sum fun k _ => by rw [eq, eq]; exact near k

theorem restore [DecidableEq E] [Fintype U] [Fintype V] [Fintype K]
    [DecidableEq U] [DecidableEq V] [DecidableEq K]
    (F : Finset E) (a : E → U) (b : E → V) (label : E → K) (x : E → ℝ) (f : U → ℕ)
    (nn : ∀ e ∈ F, 0 ≤ x e) (hi : ∀ e ∈ F, x e ≤ 1)
    (sum : ∀ i, (∑ e ∈ row a F i, x e) = (f i : ℝ)) :
    ∃ C ⊆ F, (∀ i, (row a C i).card = f i) ∧
      (∀ j, |((row b C j).card : ℝ) - ∑ e ∈ row b F j, x e| ≤ 1) ∧
      (∀ i j, |((row b (row a C i) j).card : ℝ) - ∑ e ∈ row b (row a F i) j, x e| ≤ 1) ∧
      ∀ i (D : Finset K), |(((row a C i).filter fun e => label e ∈ D).card : ℝ) -
        ∑ e ∈ (row a F i).filter (fun e => label e ∈ D), x e| ≤ Fintype.card K := by
  obtain ⟨C,sub,pattern,pair,high,rep⟩ := select_rows F
    (fun e => (a e,label e)) (fun e => (a e,b e)) Prod.fst Prod.snd x nn hi
  refine ⟨C,sub,?_, selected_error sub b x nn rep, pair_error sub a b x nn pair, ?_⟩
  · intro i
    rw [← count_rows sub]
    exact high.exact i (sum i)
  · intro i D
    exact (grouped_error label x (pair_error sub a label x nn pattern i) D).trans
      (Nat.cast_le.mpr (card_le_univ D))

end MultiTotal.Division
