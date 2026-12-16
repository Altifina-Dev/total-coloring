import MultiTotal.Owners
import TotalColoring.SlotsTightHall

/-! The matching and exchange step of Lemma 12.1. Here d = Δ and
l = λ₁ Δ. The input is the incidence table after the rare-slot restriction. -/

namespace MultiTotal.Owners

open Finset TotalColoring.Tight
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def weights (rare : Finset X) (d l : ℝ) (s : X) :=
  if s ∈ rare then 20 * d / l else 20

theorem slot_matching (A : X → X → Prop) (rare : Finset X) (d l : ℝ)
    (dl : l ≤ d) (large : 80 ≤ l)
    (size : 0.48 * d ≤ (Fintype.card X : ℝ))
    (few : (rare.card : ℝ) ≤ l / 2)
    (normal : ∀ s ∉ rare, 0.89 * Fintype.card X ≤ ((column A s).card : ℝ))
    (special : ∀ s ∈ rare, 0.9 * l ≤ ((column A s).card : ℝ))
    (loss : ∀ x, ((omitted A x).card : ℝ) ≤ 0.01 * d)
    (light : ∀ x s, A x s → s ∈ rare → ((omitted A x).card : ℝ) ≤ l / 8) :
    (assignments A).Nonempty ∧
    (∀ s, 0 < weights rare d l s ∧ weights rare d l s ≤ d / 4) ∧
    ∀ p ∈ assignments A, ∀ x, 2 * d / weights rare d l (p x) ≤ (swaps A p x).card := by
  have lp : 0 < l := by linarith
  have dp : 0 < d := by linarith
  have hall (T : Finset X) : T.card ≤ (T.biUnion (column A)).card := by
    by_cases empty : T = ∅
    · simp [empty]
    have get (s) (hs : s ∈ T) : ((column A s).card : ℝ) ≤ (T.biUnion (column A)).card :=
      Nat.cast_le.mpr (card_le_card fun _ h => mem_biUnion.mpr ⟨s, hs, h⟩)
    by_cases only : T ⊆ rare
    · obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr empty
      apply Nat.cast_le (α := ℝ) |>.mp
      have sub : (T.card : ℝ) ≤ rare.card := Nat.cast_le.mpr (card_le_card only)
      linarith only [sub, few, lp, special s (only hs), get s hs]
    obtain ⟨s, hs, out⟩ := not_subset.mp only
    by_cases all : T.biUnion (column A) = univ
    · rw [all, card_univ]
      exact card_le_univ _
    obtain ⟨x, missing⟩ : ∃ x, x ∉ T.biUnion (column A) := by
      by_contra! h
      exact all (eq_univ_of_forall h)
    have sub : T ⊆ omitted A x := fun v hv =>
      mem_filter.mpr ⟨mem_univ _, fun ok =>
        missing (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, ok⟩⟩)⟩
    have le : (T.card : ℝ) ≤ (omitted A x).card := Nat.cast_le.mpr (card_le_card sub)
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [le, loss x, size, dp, normal s out, get s hs]
  have hw (s) : 0 < weights rare d l s ∧ weights rare d l s ≤ d / 4 := by
    unfold weights
    split
    · refine ⟨div_pos (by linarith) lp, (div_le_iff₀ lp).mpr ?_⟩
      linarith only [mul_le_mul_of_nonneg_left large dp.le]
    · constructor <;> linarith
  refine ⟨?_, hw, ?_⟩
  · obtain ⟨f, inj, good⟩ := (all_card_le_biUnion_card_iff_existsInjective' (column A)).mp hall
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩)
    refine ⟨e.symm, mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩⟩
    have row := (mem_filter.mp (good (e.symm x))).2
    rwa [show f (e.symm x) = x from e.apply_symm_apply x] at row
  · intro p hp x
    have count : ((column A (p x)).card : ℝ) ≤
        (swaps A p x).card + ((omitted A x).card : ℝ) + 1 := by
      change ((column A (p x)).card : ℝ) ≤
        (options A p x x).card + ((omitted A x).card : ℝ) + 1
      exact_mod_cast options_bound A p x x
    by_cases h : p x ∈ rare
    · have hrow := light x _ ((mem_filter.mp hp).2 x) h
      have eq : 2 * d / weights rare d l (p x) = l / 10 := by
        rw [weights, ite_eq_left h, div_div_eq_mul_div]
        apply (div_eq_iff (by positivity : 20 * d ≠ 0)).mpr
        ring
      rw [eq]
      linarith only [count, hrow, special _ h, large]
    · rw [weights, ite_eq_right h]
      linarith only [count, loss x, size, normal _ h, large, dl]

end
end MultiTotal.Owners
