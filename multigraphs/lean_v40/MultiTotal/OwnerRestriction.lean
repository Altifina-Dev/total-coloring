import MultiTotal.OwnerHall

/-! Lemma 12.1 from the incidence estimates for a single part.
Put d = Δ, l = λ₁ Δ, z = g₁ √β Δ. The table A precedes the extra
restriction. The estimates on A from the geometry of the cores remain
separate. -/

namespace MultiTotal.Owners

open Finset TotalColoring.Tight
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem incidence (A : X → X → Prop) :
    (∑ s, ((Fintype.card X : ℝ) - (column A s).card)) =
      ∑ x, ((omitted A x).card : ℝ) := by
  have inv (s : X) : (column A s)ᶜ = omitted (fun i j => A j i) s := by
    ext x
    simp [omitted, column]
  have count (s : X) : (Fintype.card X : ℝ) - (column A s).card =
      ((omitted (fun i j => A j i) s).card : ℝ) := by
    rw [← inv, card_compl, Nat.cast_sub (card_le_univ _)]
  simp_rw [count]
  simp only [omitted, ← sum_boole]
  exact sum_comm

omit [DecidableEq X] in
private theorem threshold (f : X → ℝ) (nn : ∀ x, 0 ≤ f x)
    (F : Finset X) {a : ℝ} (high : ∀ x ∈ F, a ≤ f x) :
    (F.card : ℝ) * a ≤ ∑ x, f x := by
  calc
    _ = ∑ _x ∈ F, a := by simp
    _ ≤ ∑ x ∈ F, f x := sum_le_sum high
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => nn x

omit [DecidableEq X] in
private theorem in_col (A : X → X → Prop) (x s : X) : x ∈ column A s ↔ A x s := by
  simp [column]

omit [DecidableEq X] in
private theorem in_omit (A : X → X → Prop) (x s : X) : s ∈ omitted A x ↔ ¬A x s := by
  simp [omitted]

theorem restrict_slots (A : X → X → Prop) (d l z : ℝ)
    (dl : l ≤ d) (large : 80 ≤ l) (size : 0.48 * d ≤ (Fintype.card X : ℝ))
    (small : 48000 * z * d ≤ l ^ 2)
    (rows : ∀ x, ((omitted A x).card : ℝ) + 13000 * z ≤ 0.01 * d)
    (cols : ∀ s, l ≤ ((column A s).card : ℝ))
    (total : (∑ x, ((omitted A x).card : ℝ)) ≤ 600 * z * d) :
    ∃ (B : X → X → Prop) (rare : Finset X),
      (∀ x s, B x s → A x s) ∧ (rare.card : ℝ) ≤ 13000 * z ∧
      (assignments B).Nonempty ∧
      (∀ s, 0 < weights rare d l s ∧ weights rare d l s ≤ d / 4) ∧
      ∀ p ∈ assignments B, ∀ x, 2 * d / weights rare d l (p x) ≤ (swaps B p x).card := by
  let R := univ.filter fun s => ((column A s).card : ℝ) < 0.9 * Fintype.card X
  let F := univ.filter fun x => l / 8 < ((omitted A x).card : ℝ)
  let B := fun x s => A x s ∧ (s ∈ R → x ∉ F)
  have dp : 0 < d := by linarith
  have lp : 0 < l := by linarith
  have rare : (R.card : ℝ) ≤ 13000 * z := by
    have pay := threshold (fun s => (Fintype.card X : ℝ) - (column A s).card)
      (fun s => sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ _))) R (a := 0.048 * d)
      (fun s hs => by linarith only [size, (mem_filter.mp hs).2])
    rw [incidence] at pay
    have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) R.card) dp.le
    apply (mul_le_mul_iff_left₀ dp).mp
    linarith only [pay, total, nn]
  have few : (F.card : ℝ) ≤ 0.1 * l := by
    have pay := threshold (fun x => ((omitted A x).card : ℝ)) (fun _ => Nat.cast_nonneg _)
      F (a := l / 8) (fun _ h => (mem_filter.mp h).2.le)
    apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [pay, total, small]
  have fewR : (R.card : ℝ) ≤ l / 2 := by
    apply (mul_le_mul_iff_left₀ dp).mp
    linarith only [mul_le_mul_of_nonneg_right rare dp.le, small,
      mul_le_mul_of_nonneg_left dl lp.le, sq_nonneg l]
  refine ⟨B, R, fun _ _ h => h.1, rare, slot_matching B R d l dl large size fewR ?_ ?_ ?_ ?_⟩
  · intro s hs
    have eq : column B s = column A s := by ext x; simp [column, B, hs]
    have h : 0.9 * Fintype.card X ≤ ((column A s).card : ℝ) :=
      le_of_not_gt fun lt => hs (mem_filter.mpr ⟨mem_univ _, lt⟩)
    rw [eq]
    linarith only [h, size, dp]
  · intro s _
    have sub : column A s ⊆ column B s ∪ F := by
      intro x hx
      by_cases h : x ∈ F
      · exact mem_union_right _ h
      exact mem_union_left _ ((in_col B x s).mpr ⟨(in_col A x s).mp hx, fun _ => h⟩)
    have h : ((column A s).card : ℝ) ≤ (column B s).card + (F.card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    linarith only [cols s, h, few]
  · intro x
    have sub : omitted B x ⊆ omitted A x ∪ R := by
      intro s hs
      by_cases h : s ∈ R
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun a =>
        (in_omit B x s).mp hs ⟨a, fun r => (h r).elim⟩⟩)
    have h : ((omitted B x).card : ℝ) ≤ (omitted A x).card + (R.card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    linarith only [rows x, h, rare]
  · intro x s ok hs
    have good : x ∉ F := ok.2 hs
    have eq : omitted B x = omitted A x := by ext i; simp [omitted, B, good]
    rw [eq]
    exact le_of_not_gt fun gt => good (mem_filter.mpr ⟨mem_univ _, gt⟩)

end
end MultiTotal.Owners
