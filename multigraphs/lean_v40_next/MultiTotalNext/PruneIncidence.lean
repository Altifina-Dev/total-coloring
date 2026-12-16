import MultiTotalNext.Prune

/-! Artificial-edge incidence charges. On an arbitrary test set one pays
only for non-high vertices and short targets, with no double charge
for a target. A neighborhood has short neighbors from at most one block. -/

namespace MultiTotal.Protect.PruneData.Pruned

open Finset
open scoped Classical

variable {V E I : Type} [Fintype V] {G : Graph V E} {W L R : Finset E}
    {k : ℕ} {f q : V → ℕ} {P : PruneData I G W L k f} {T : Finset V}
    (h : P.Pruned R T q)

include h

theorem artificial_le (x : V) : q x ≤ k := by
  have := h.reg x
  omega

theorem cap (x : V) : q x ≤ max 1 (f x) := by
  by_cases hx : x ∈ T
  · rw [h.one x hx]
    exact le_max_left _ _
  · exact (h.bound x hx).trans (le_max_right _ _)

theorem charge (S : Finset V) :
    ∑ x ∈ S, q x ≤ (∑ x ∈ S.filter (fun x => ¬ P.high x), f x) + (S ∩ T).card := by
  have eq : (S ∩ T).card = ∑ x ∈ S, if x ∈ T then (1 : ℕ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  rw [eq, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases target : x ∈ T
  · rw [h.one x target, ite_eq_left target]
    omega
  by_cases high : P.high x
  · rw [h.zero x high]
    exact Nat.zero_le _
  rw [ite_eq_left high, ite_eq_right target, add_zero]
  exact h.bound x target

theorem one_block (S : Finset V) (i : I) (same : ∀ x ∈ S, P.short x → P.block x = i) :
    ∑ x ∈ S, q x ≤ (∑ x ∈ S.filter (fun x => ¬ P.high x), f x) +
      load (excess G W k) P.block i := by
  refine (h.charge S).trans (add_le_add le_rfl ?_)
  rw [← h.count i]
  refine card_le_card fun x hx => ?_
  obtain ⟨hs, ht⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨ht, same x hs (h.targets x ht).1⟩

theorem no_short (S : Finset V) (away : ∀ x ∈ S, ¬ P.short x) :
    ∑ x ∈ S, q x ≤ ∑ x ∈ S, f x := by
  refine sum_le_sum fun x hx => h.bound x ?_
  exact fun ht => away x hx (h.targets x ht).1

end MultiTotal.Protect.PruneData.Pruned
