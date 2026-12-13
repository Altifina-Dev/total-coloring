import TotalColoring.SlotsMixed
import Conformability.Pairs

/-!
# Groups and prescribed colors in a tight ordinary core

The minimum degree of the complement suffices for the required number
of disjoint nonedges. Grouping their endpoints leaves one group per
vertex-color slot. Choose distinct colors covering at least half the
odd columns, before deciding which group receives which slot.
-/

namespace TotalColoring.Tight

open Finset SimpleGraph Conformability
open scoped Classical
open private tally from Conformability.Pairs

variable {n d k : ℕ}

private theorem tally_eq {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    tally p = (univ.filter p).card := by
  unfold tally
  congr 2

theorem groups (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (degree : ∀ x, H.degree x ≤ d)
    (room : n ≤ 2 * (d + 2)) :
    ∃ g : H.Coloring (Fin (min n (d + 2))), Function.Surjective g ∧
      (∀ i, (univ.filter fun x => g x = i).card ≤ 2) ∧
      (univ.filter fun i => (univ.filter fun x => g x = i).card = 2).card = n - (d + 2) := by
  let k := min n (d + 2)
  have pairs : HasMatchingOfSize Hᶜ (n - k) := by
    apply hasMatchingOfSize_of_degree
    · intro x
      rw [H.degree_compl, Fintype.card_fin]
      have := degree x
      unfold k
      omega
    · rw [Fintype.card_fin]
      unfold k
      omega
  obtain ⟨g, two, _, none, cap⟩ := coloringOfIndependentPairs H (k := k) pairs
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at none
  have zero : classesOfSize g 0 = 0 := none.trans (by unfold k; omega)
  refine ⟨g, ?_, cap, ?_⟩
  · intro i
    by_contra! h
    have single : tally (fun x => g x = i) = 0 := by
      rw [tally_eq]
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => h x (mem_filter.mp hx).2)
    rw [classesOfSize, tally_eq] at zero
    exact (Nat.ne_of_gt (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, single⟩⟩)) zero
  · rw [classesOfSize, tally_eq] at two
    have eq : n - k = n - (d + 2) := by unfold k; omega
    rw [eq] at two
    refine Eq.trans (congrArg card (filter_congr ?_)) two
    intro i _
    rw [tally_eq]

/-- The chosen palette can include every odd column up to the number
of groups. This guarantees the weaker half-odd condition. -/
theorem names (p : Fin (d + 2) → ℕ) (binary : ∀ c, p c ≤ 1) (size : k ≤ d + 2)
    (room : d + 2 ≤ 2 * k) :
    ∃ name : Fin k ↪ Fin (d + 2),
      ∀ f : Fin (d + 2) → ℕ, (∀ i, 0 < f (name i)) →
        (∑ c, p c) ≤ 2 * ∑ c, if 0 < f c then p c else 0 := by
  let T := univ.filter fun c => p c = 1
  have full : T.card ≤ d + 2 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have all : ∑ c, p c = T.card := by
    unfold T
    rw [card_filter]
    refine sum_congr rfl fun c _ => ?_
    have := binary c
    split <;> omega
  obtain ⟨R, sub, count⟩ := exists_subset_card_eq (min_le_left T.card k)
  obtain ⟨S, incl, _, eq⟩ := exists_subsuperset_card_eq (subset_univ R)
    (show R.card ≤ k by omega) (by rwa [card_univ, Fintype.card_fin])
  let e := (Finset.equivFinOfCardEq eq).symm
  let name := e.toEmbedding.trans (Function.Embedding.subtype (fun c => c ∈ S))
  refine ⟨name, fun f used => ?_⟩
  have le : R.card ≤ ∑ c, if 0 < f c then p c else 0 := by
    calc
      _ = ∑ _c ∈ R, 1 := by simp
      _ = ∑ c ∈ R, if 0 < f c then p c else 0 := by
        apply sum_congr rfl
        intro c hc
        obtain ⟨i, hi⟩ := e.surjective ⟨c, incl hc⟩
        have h : name i = c := congrArg Subtype.val hi
        rw [ite_eq_left (show 0 < f c from h ▸ used i)]
        exact (mem_filter.mp (sub hc)).2.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

end TotalColoring.Tight
