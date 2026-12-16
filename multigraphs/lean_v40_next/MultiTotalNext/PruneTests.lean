import MultiTotalNext.PruneMove
import MultiTotalNext.PruneIncidence

/-! Lemma 7.6, the two incidence estimates for artificial edges. The
error term err d is d^(3/4). Use Replacements.excess_load for the
comparison between excess and receipts in every block. -/

namespace MultiTotal.Protect.PruneData.Pruned

open Finset TotalColoring.Split
open scoped Classical

variable {V E I : Type} [Fintype V] {G : Graph V E} {W L R : Finset E}
    {k d N : ℕ} {f q : V → ℕ} {P : PruneData I G W L k f} {T : Finset V}
    {θ θ₁ γ η : ℝ} (h : P.Pruned R T q)

include h

theorem neighborhood (S : Finset V) (receipts : V → ℕ)
    (comparison : ∀ i, load (excess G W k) P.block i ≤ load receipts P.block i)
    (single : ∃ i, ∀ x ∈ S, P.short x → P.block x = i)
    (low : ∑ x ∈ S.filter (fun x => ¬ P.high x ∧ ¬ P.undersized x), (f x : ℝ) ≤ 4 * θ * d)
    (small : ∑ x ∈ S.filter P.undersized, (f x : ℝ) ≤ 13 * θ₁ * d)
    (cost : ∀ i, (load receipts P.block i : ℝ) ≤
      (24 * η * d + 9 * err d) / (θ * γ)) (hp : 0 < θ * γ) :
    ∑ x ∈ S, (q x : ℝ) ≤ (4 * θ + 13 * θ₁) * d +
      (24 * η * d + 10 * err d) / (θ * γ) := by
  obtain ⟨i, same⟩ := single
  have cap := (Nat.cast_le (α := ℝ)).mpr (h.one_block S i same)
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at cap
  have cost' := (Nat.cast_le.mpr (comparison i)).trans (cost i)
  have both : ∑ x ∈ S.filter (fun x => ¬ P.high x), (f x : ℝ) ≤
      (∑ x ∈ S.filter (fun x => ¬ P.high x ∧ ¬ P.undersized x), (f x : ℝ)) +
        ∑ x ∈ S.filter P.undersized, (f x : ℝ) := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hi : P.high x <;> by_cases un : P.undersized x <;> simp [hi, un]
  refine cap.trans (add_le_add (both.trans ((add_le_add low small).trans_eq (by ring))) ?_)
  refine cost'.trans (div_le_div_of_nonneg_right ?_ hp.le)
  linarith only [show 0 ≤ err d by unfold err; positivity]

/-- At every block with zero receipts the short vertices are untouched. -/
theorem clear (S : Finset V) (receipts : V → ℕ)
    (comparison : ∀ i, load (excess G W k) P.block i ≤ load receipts P.block i)
    (empty : ∀ x ∈ S, P.short x → load receipts P.block (P.block x) = 0) :
    ∑ x ∈ S, (q x : ℝ) ≤ ∑ x ∈ S, (f x : ℝ) := by
  refine sum_le_sum fun x hx => Nat.cast_le.mpr (h.bound x ?_)
  intro ht
  have hit : 0 < (T.filter fun z => P.block z = P.block x).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨ht, rfl⟩⟩
  rw [h.count] at hit
  have hi := hit.trans_le (comparison _)
  rw [empty x hx (h.targets x ht).1] at hi
  exact lt_irrefl _ hi

theorem bipartite (S : Finset V) (receipts : V → ℕ)
    (comparison : ∀ i, load (excess G W k) P.block i ≤ load receipts P.block i)
    (empty : ∀ x ∈ S, P.short x → load receipts P.block (P.block x) = 0)
    (cap : ∑ x ∈ S, (f x : ℝ) ≤ 6 * η * d + err d) :
    ∑ x ∈ S, (q x : ℝ) ≤ 6 * η * d + err d :=
  (h.clear S receipts comparison empty).trans cap

/-- An ordinary padding graph is either unaffected or has the smaller
selection bound for undersized cores and receives at most d replacements. -/
theorem ordinary (S : Finset V) (receipts : V → ℕ) (dp : 0 < d) (small : η ≤ 1)
    (comparison : ∀ i, load (excess G W k) P.block i ≤ load receipts P.block i)
    (cases' :
      ((∀ x ∈ S, P.short x → load receipts P.block (P.block x) = 0) ∧
        ∑ x ∈ S, (f x : ℝ) ≤ 7 * ((N : ℝ) + 2) * d) ∨
      (∃ i, (∀ x ∈ S, P.short x → P.block x = i) ∧ load receipts P.block i ≤ d ∧
        ∑ x ∈ S, (f x : ℝ) ≤ 6 * η * d + err d)) :
    ∑ x ∈ S, (q x : ℝ) ≤ 7 * ((N : ℝ) + 2) * d := by
  rcases cases' with ⟨empty, cap⟩ | ⟨i, single, paid, cap⟩
  · exact (h.clear S receipts comparison empty).trans cap
  have one := (Nat.cast_le (α := ℝ)).mpr (h.one_block S i single)
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at one
  have low : (load (excess G W k) P.block i : ℝ) ≤ d :=
    Nat.cast_le.mpr ((comparison i).trans paid)
  have part : ∑ x ∈ S.filter (fun x => ¬ P.high x), (f x : ℝ) ≤ ∑ x ∈ S, (f x : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have errle : err d ≤ (d : ℝ) := by
    rw [err]
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast dp : (1 : ℝ) ≤ d) (by norm_num)
  linarith only [one, part, low, cap, errle, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d),
    Nat.cast_nonneg (α := ℝ) d, show 0 ≤ (N : ℝ) * d by positivity]

theorem exceptional (S : Finset V) (away : ∀ x ∈ S, ¬ P.short x)
    (cap : ∑ x ∈ S, (f x : ℝ) ≤ 6 * S.card + err d) :
    ∑ x ∈ S, (q x : ℝ) ≤ 6 * S.card + err d := by
  rw [← Nat.cast_sum] at cap ⊢
  exact (Nat.cast_le.mpr (h.no_short S away)).trans cap

end MultiTotal.Protect.PruneData.Pruned
