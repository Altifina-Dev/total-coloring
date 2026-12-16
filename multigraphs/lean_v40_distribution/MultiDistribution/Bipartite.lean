import MultiOdd.Division
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
For a grouped bipartite core, use the product of the residual weights
divided by their common total. We count crossing pairs in both
directions using the paired cut estimate from the odd-set argument.
-/

namespace MultiTotal.Distribution

open Finset

section

variable {V : Type} [DecidableEq V]

private theorem rectangle (L R S T : Finset V) (w : V → V → ℝ) (c : ℝ)
    (nn : ∀ x y, 0 ≤ w x y) (bound : ∀ x ∈ L, ∀ y ∈ R, c ≤ w x y)
    (incl : R \ S ⊆ T) :
    ((S ∩ L).card : ℝ) * (R \ S).card * c ≤ ∑ x ∈ S ∩ L, ∑ y ∈ T, w x y := by
  calc
    _ = ∑ _x ∈ S ∩ L, ∑ _y ∈ R \ S, c := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => le_trans ?_
        (sum_le_sum_of_subset_of_nonneg incl fun y _ _ => nn x y)
      exact sum_le_sum fun y hy => bound x (mem_inter.mp hx).2 y (mem_sdiff.mp hy).1

private theorem bipartite_cut (L R : Finset V) (w : V → V → ℝ)
    (dis : Disjoint L R) (size : 10000 ≤ min L.card R.card)
    (ratio : (0.999:ℝ) * (max L.card R.card:ℕ) ≤ (min L.card R.card:ℕ))
    (nn : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x)
    (bound : ∀ x ∈ L, ∀ y ∈ R, 0.98 / (max L.card R.card : ℕ) ≤ w x y)
    (S : Finset V) (sub : S ⊆ L ∪ R) (inside : 2 ≤ S.card)
    (outside : 2 ≤ ((L ∪ R) \ S).card) :
    1 ≤ ∑ x ∈ S, ∑ y ∈ (L ∪ R) \ S, w x y := by
  let k := max L.card R.card
  let T := (L ∪ R) \ S
  have large : 1000 ≤ k := by unfold k; omega
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have both : 999*k ≤ 1000*min L.card R.card := by
    change 0.999 * (k : ℝ) ≤ (min L.card R.card : ℕ) at ratio
    exact_mod_cast (show 999 * (k:ℝ) ≤ 1000 * (min L.card R.card:ℕ) by linarith only [ratio])
  have sep : Disjoint (S ∩ L) (S ∩ R) := dis.mono inter_subset_right inter_subset_right
  have parts : (S ∩ L) ∪ (S ∩ R) = S := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr sub]
  have add : (S ∩ L).card + (S ∩ R).card = S.card :=
    (card_union_of_disjoint sep).symm.trans (congrArg card parts)
  have rest : (L.card - (S ∩ L).card) + (R.card - (S ∩ R).card) = T.card := by
    unfold T
    rw [card_sdiff_of_subset sub, card_union_of_disjoint dis]
    have l := card_le_card (show S ∩ L ⊆ L from inter_subset_right)
    have r := card_le_card (show S ∩ R ⊆ R from inter_subset_right)
    omega
  have pairs := (MultiTotal.Odd.paired_division large
    (a := L.card) (b := R.card) (i := (S ∩ L).card) (j := (S ∩ R).card)
    ⟨by omega, le_max_left _ _⟩ ⟨by omega, le_max_right _ _⟩
    (card_le_card inter_subset_right) (card_le_card inter_subset_right)).many
    (le_min (inside.trans_eq add.symm) (outside.trans_eq rest.symm))
  rw [← card_sdiff, ← card_sdiff] at pairs
  have count : 199 * (k : ℝ) ≤ 100 * (((S ∩ L).card : ℝ) * (R \ S).card +
      (S ∩ R).card * ((L \ S).card : ℝ)) := by exact_mod_cast pairs
  have first : R \ S ⊆ T := fun _ h =>
    mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have last : L \ S ⊆ T := fun _ h =>
    mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have total := add_le_add (rectangle L R S T w (0.98 / k) nn bound first)
    (rectangle R L S T w (0.98 / k) nn
      (fun x hx y hy => (bound y hy x hx).trans_eq (sym y x)) last)
  rw [← add_mul, ← mul_div_assoc, ← sum_union sep, parts] at total
  refine le_trans ?_ total
  rw [le_div_iff₀ pos]
  linarith only [count, pos]

private theorem product_row [Fintype V] (R : Finset V) (b : V → ℝ) (w : V → V → ℝ)
    (t : ℝ) (pos : 0 < t) (total : ∑ y ∈ R, b y = t) (x : V)
    (formula : ∀ y, w x y = if y ∈ R then b x * b y / t else 0) :
    ∑ y, w x y = b x := by
  simp_rw [formula]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, ← mul_sum,
    total, mul_div_cancel_right₀ _ pos.ne']

end

theorem bipartite {V : Type} [Fintype V] [DecidableEq V] (L R : Finset V) (b : V → ℝ)
    (dis : Disjoint L R) (size : 10000 ≤ min L.card R.card)
    (ratio : (0.999:ℝ) * (max L.card R.card:ℕ) ≤ (min L.card R.card:ℕ))
    (lo : ∀ x ∈ L ∪ R, (0.99:ℝ) ≤ b x) (hi : ∀ x ∈ L ∪ R, b x ≤ 1)
    (balance : (∑ x ∈ L, b x) = ∑ x ∈ R, b x) :
    ∃ a : V → V → ℝ, (∀ x y, 0 ≤ a x y) ∧ (∀ x y, a x y = a y x) ∧
      (∀ x, a x x = 0) ∧
      (∀ x y, a x y ≠ 0 → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) ∧
      (∀ x ∈ L ∪ R, (∑ y, a x y) = b x) ∧
      ∀ S ⊆ L ∪ R, 2 ≤ S.card → 2 ≤ ((L ∪ R) \ S).card →
        1 ≤ ∑ x ∈ S, ∑ y ∈ (L ∪ R) \ S, a x y := by
  let t := ∑ x ∈ L, b x
  let a (x y : V) := if (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L) then b x * b y / t else 0
  have pos : 0 < t := by
    have low : (∑ _x ∈ L, (0.99:ℝ)) ≤ t :=
      sum_le_sum fun x hx => lo x (mem_union_left _ hx)
    rw [sum_const, nsmul_eq_mul] at low
    have l : (0:ℝ) < L.card := by exact_mod_cast (show 0 < L.card by omega)
    exact (mul_pos l (by norm_num)).trans_le low
  have cap : t ≤ (max L.card R.card : ℕ) := by
    apply le_trans _ (Nat.cast_le.mpr (le_max_left L.card R.card))
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := L) (fun x hx => hi x (mem_union_left _ hx))
  have sym (x y) : a x y = a y x := by
    simp only [a, mul_comm, and_comm, or_comm]
  have lower (x) (hx : x ∈ L) (y) (hy : y ∈ R) :
      0.98 / (max L.card R.card : ℕ) ≤ a x y := by
    have u := lo x (mem_union_left _ hx)
    have v := lo y (mem_union_right _ hy)
    have prod := mul_le_mul u v (by norm_num) (by linarith only [u])
    rw [show a x y = b x * b y / t from ite_eq_left (.inl ⟨hx,hy⟩)]
    exact (div_le_div_of_nonneg_left (by norm_num) pos cap).trans
      (div_le_div_of_nonneg_right (by linarith only [prod]) pos.le)
  have nn (x y) : 0 ≤ a x y := by
    by_cases h : (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)
    · rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact (by positivity : 0 ≤ (0.98 : ℝ) / (max L.card R.card : ℕ)).trans (lower x hx y hy)
      · rw [sym]
        exact (by positivity : 0 ≤ (0.98 : ℝ) / (max L.card R.card : ℕ)).trans (lower y hy x hx)
    exact le_of_eq (ite_eq_right h).symm
  refine ⟨a, nn, sym, ?_, ?_, ?_, bipartite_cut L R a dis size ratio nn sym lower⟩
  · intro x
    exact ite_eq_right fun h => h.elim (fun h => disjoint_left.mp dis h.1 h.2)
      (fun h => disjoint_left.mp dis h.2 h.1)
  · exact fun _ _ nz => by_contra fun h => nz (ite_eq_right h)
  · intro x hx
    rcases mem_union.mp hx with l | r
    · exact product_row R b a t pos balance.symm x
        (fun y => by simp [a, l, disjoint_left.mp dis l])
    · exact product_row L b a t pos rfl x
        (fun y => by simp [a, r, disjoint_left.mp dis.symm r])

end MultiTotal.Distribution
