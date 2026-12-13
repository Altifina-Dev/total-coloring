import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Fintype.BigOperators

/-! Pair the odd incidence classes one pair at a time. Moving one
incidence makes both classes even, and neither is touched again.
A half of a modified class consequently differs from half of its
original size by at most one half. -/

namespace TotalColoring.Split

open Finset
open scoped Classical

variable {E I : Type} [Fintype E] [DecidableEq I]

def fiber (ℓ : E → I) (i : I) := univ.filter fun e => ℓ e = i

structure Grouping (ℓ ℓ' : E → I) : Prop where
  even : ∀ i, Even (fiber ℓ' i).card
  near : ∀ i, (fiber ℓ' i ⊆ fiber ℓ i ∧ (fiber ℓ i).card ≤ (fiber ℓ' i).card + 1) ∨
    (fiber ℓ i ⊆ fiber ℓ' i ∧ (fiber ℓ' i).card ≤ (fiber ℓ i).card + 1)
  fixed : ∀ i, Even (fiber ℓ i).card → fiber ℓ' i = fiber ℓ i

section

variable [Fintype I]

private def odds (ℓ : E → I) := univ.filter fun i => Odd (fiber ℓ i).card

private theorem odd_mem {ℓ : E → I} {i : I} :
    i ∈ odds ℓ ↔ ¬Even (fiber ℓ i).card := by
  simp [odds]

private theorem pair_exists (ℓ : E → I) (h : Even (Fintype.card E)) (nonempty : odds ℓ ≠ ∅) :
    ∃ i ∈ odds ℓ, ∃ j ∈ odds ℓ, i ≠ j := by
  have total : ∑ i, (fiber ℓ i).card = Fintype.card E := by
    simpa [fiber] using sum_card_fiberwise_eq_card_filter univ univ ℓ
  have parity : Even (odds ℓ).card :=
    (even_sum_iff_even_card_odd (s := univ) (fun i => (fiber ℓ i).card)).mp (by rwa [total])
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr nonempty)
  rw [Nat.even_iff] at parity
  exact one_lt_card.mp (by omega)

private theorem group_aux (h : Even (Fintype.card E)) (s : Finset I) :
    ∀ ℓ : E → I, odds ℓ = s → ∃ ℓ', Grouping ℓ ℓ' := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro ℓ hs
    subst s
    by_cases empty : odds ℓ = ∅
    · refine ⟨ℓ, fun i => ?_, fun _ => .inl ⟨Subset.rfl, Nat.le_succ _⟩, fun _ _ => rfl⟩
      by_contra no
      have mem : i ∈ odds ℓ := odd_mem.mpr no
      rw [empty] at mem
      exact notMem_empty _ mem
    obtain ⟨i, hi, j, hj, ne⟩ := pair_exists ℓ h empty
    have oi := odd_mem.mp hi
    have oj := odd_mem.mp hj
    have pos : 0 < (fiber ℓ i).card := by
      rw [Nat.even_iff] at oi
      omega
    obtain ⟨e, he⟩ := card_pos.mp pos
    have old := (mem_filter.mp he).2
    have absent : e ∉ fiber ℓ j := fun hed => ne (old.symm.trans (mem_filter.mp hed).2)
    let g := Function.update ℓ e j
    have lost : fiber g i = (fiber ℓ i).erase e := by
      ext x
      by_cases hx : x = e
      · subst x
        simp [fiber, g, ne.symm]
      · simp [fiber, g, hx]
    have gained : fiber g j = insert e (fiber ℓ j) := by
      ext x
      by_cases hx : x = e
      · subst x
        simp [fiber, g]
      · simp [fiber, g, hx]
    have other (k : I) (ki : k ≠ i) (kj : k ≠ j) : fiber g k = fiber ℓ k := by
      ext x
      by_cases hx : x = e
      · subst x
        simp [fiber, g, old, ki.symm, kj.symm]
      · simp [fiber, g, Function.update_of_ne hx]
    have ei : Even (fiber g i).card := by
      rw [lost, Nat.even_iff]
      have := card_erase_add_one he
      rw [Nat.even_iff] at oi
      omega
    have ej : Even (fiber g j).card := by
      rw [gained, card_insert_of_notMem absent, Nat.even_iff]
      rw [Nat.even_iff] at oj
      omega
    have less : odds g ⊂ odds ℓ := by
      refine ⟨?_, fun back => odd_mem.mp (back hi) ei⟩
      intro k hk
      have no := odd_mem.mp hk
      have ki : k ≠ i := fun eq => no (eq.symm ▸ ei)
      have kj : k ≠ j := fun eq => no (eq.symm ▸ ej)
      rw [other k ki kj] at no
      exact odd_mem.mpr no
    obtain ⟨ℓ', result⟩ := ih _ less g rfl
    refine ⟨ℓ', result.even, ?_, ?_⟩
    · intro k
      by_cases ki : k = i
      · subst k
        rw [result.fixed i ei, lost]
        exact .inl ⟨erase_subset _ _, (card_erase_add_one he).ge⟩
      by_cases kj : k = j
      · subst k
        rw [result.fixed j ej, gained]
        exact .inr ⟨subset_insert _ _, card_insert_le _ _⟩
      rw [← other k ki kj]
      exact result.near k
    · intro k hk
      have ki : k ≠ i := fun eq => oi (eq ▸ hk)
      have kj : k ≠ j := fun eq => oj (eq ▸ hk)
      rw [← other k ki kj] at hk ⊢
      exact result.fixed k hk

theorem even_group (ℓ : E → I) (h : Even (Fintype.card E)) : ∃ ℓ', Grouping ℓ ℓ' :=
  group_aux h (odds ℓ) ℓ rfl

end

variable {ℓ ℓ' : E → I}

private theorem selected_bounds (U : Finset E) (i : I) (sub : fiber ℓ i ⊆ fiber ℓ' i) :
    (U.filter fun e => ℓ e = i).card ≤ (U.filter fun e => ℓ' e = i).card ∧
    (U.filter fun e => ℓ' e = i).card + (fiber ℓ i).card ≤
      (U.filter fun e => ℓ e = i).card + (fiber ℓ' i).card := by
  classical
  have eq (m : E → I) : ((fiber m i).filter fun e => e ∈ U) = U.filter fun e => m e = i := by
    ext x
    simp [fiber, and_comm]
  rw [← eq, ← eq]
  have yes := card_le_card (filter_subset_filter (fun e => e ∈ U) sub)
  have no := card_le_card (filter_subset_filter (fun e => ¬e ∈ U) sub)
  have a := card_filter_add_card_filter_not (s := fiber ℓ i) (fun e => e ∈ U)
  have b := card_filter_add_card_filter_not (s := fiber ℓ' i) (fun e => e ∈ U)
  exact ⟨yes, by omega⟩

theorem Grouping.split_bounds (g : Grouping ℓ ℓ') (U : Finset E)
    (half : ∀ i, 2 * (U.filter fun e => ℓ' e = i).card = (fiber ℓ' i).card) (i : I) :
    2 * (U.filter fun e => ℓ e = i).card ≤ (fiber ℓ i).card + 1 ∧
    (fiber ℓ i).card ≤ 2 * (U.filter fun e => ℓ e = i).card + 1 := by
  have exact_half := half i
  rcases g.near i with ⟨sub, bound⟩ | ⟨sub, bound⟩
  · have size := card_le_card sub
    have sel := selected_bounds U i sub
    omega
  · have size := card_le_card sub
    have sel := selected_bounds U i sub
    omega

theorem Grouping.split (g : Grouping ℓ ℓ') (U : Finset E)
    (half : ∀ i, 2 * (U.filter fun e => ℓ' e = i).card = (fiber ℓ' i).card) (i : I) :
    let n := 2 * (U.filter fun e => ℓ e = i).card
    let m := (fiber ℓ i).card
    n - m + (m - n) ≤ 1 := by
  have := g.split_bounds U half i
  dsimp only
  omega

end TotalColoring.Split
