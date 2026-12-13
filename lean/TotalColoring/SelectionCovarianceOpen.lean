import TotalColoring.SelectionCovariance

/-!
# Open coordinates in the two-run coupling

A set of distinct coordinates that must each be open in at least one
copy has probability at most the product of their doubled opening rates.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

namespace Source

variable {P A : Type*} [Fintype P] [DecidableEq P] [Fintype A]
  (D : Source P A) (S : Schedule P A)

open scoped Classical in
def openRate (p : P) := ∑ a, if S.opened p a then D.atom p a else 0

open scoped Classical in
def pairRate (p : P) :=
  ∑ a, ∑ b, if S.opened p a ∨ S.opened p b then D.atom p a * D.atom p b else 0

omit [Fintype P] [DecidableEq P] in
theorem pair_bounds (p : P) : 0 ≤ D.pairRate S p ∧ D.pairRate S p ≤ 2 * D.openRate S p := by
  classical
  constructor
  · apply sum_nonneg
    intro a _
    apply sum_nonneg
    intro b _
    split
    · exact mul_nonneg (D.nonneg _ _) (D.nonneg _ _)
    · exact le_rfl
  · let r (a : A) := if S.opened p a then D.atom p a else 0
    calc
      _ ≤ ∑ a, ∑ b, (r a * D.atom p b + D.atom p a * r b) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        have hm := mul_nonneg (D.nonneg p a) (D.nonneg p b)
        by_cases ha : S.opened p a <;> by_cases hb : S.opened p b <;> simp [r, ha, hb, hm]
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul, D.total, mul_one, one_mul]
        exact (two_mul _).symm

open scoped Classical in
theorem independent_copies (E : P → A → A → Prop) :
    D.copies.prob (fun z => ∀ p, E p (z.1 p) (z.2 p)) =
      ∏ p, ∑ a, ∑ b, if E p a b then D.atom p a * D.atom p b else 0 := by
  classical
  let m (p : P) (a b : A) := if E p a b then D.atom p a * D.atom p b else 0
  calc
    _ = ∑ x : P → A, ∑ y : P → A, ∏ p, m p (x p) (y p) := by
      unfold Law.prob copies Law.tensor law
      dsimp only
      rw [sum_product]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases h : ∀ p, E p (x p) (y p)
      · simp [m, h, prod_mul_distrib]
      · obtain ⟨p, hp⟩ := not_forall.mp h
        rw [ite_eq_right h]
        exact (prod_eq_zero (mem_univ p) (by simp [m, hp])).symm
    _ = ∑ x : P → A, ∏ p, ∑ b, m p (x p) b := by
      apply sum_congr rfl
      intro x _
      exact (Fintype.prod_sum (κ := fun _ => A) (fun p b => m p (x p) b)).symm
    _ = _ := (Fintype.prod_sum (κ := fun _ => A) (fun p a => ∑ b, m p a b)).symm

theorem all_open (B : Finset P) :
    D.copies.prob (fun z => ∀ p ∈ B, S.either z p) = ∏ p ∈ B, D.pairRate S p := by
  classical
  let E (p : P) (a b : A) := p ∈ B → S.opened p a ∨ S.opened p b
  calc
    _ = ∏ p, ∑ a, ∑ b, @ite ℝ (E p a b) (Classical.propDecidable _) (D.atom p a * D.atom p b) 0 :=
      D.independent_copies E
    _ = ∏ p, if p ∈ B then D.pairRate S p else 1 := by
      apply prod_congr rfl
      intro p _
      by_cases hp : p ∈ B
      · simp [E, hp, pairRate]
      · simp [E, hp, ← mul_sum, D.total]
    _ = _ := by rw [prod_ite_mem, univ_inter]

theorem all_open_le (B : Finset P) (w : P → ℝ) (hw : ∀ p, 2 * D.openRate S p ≤ w p) :
    D.copies.prob (fun z => ∀ p ∈ B, S.either z p) ≤ ∏ p ∈ B, w p := by
  rw [all_open]
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    rw [prod_insert hp, prod_insert hp]
    have h := (D.pair_bounds S p).2.trans (hw p)
    exact mul_le_mul h ih (prod_nonneg fun q _ => (D.pair_bounds S q).1)
      ((D.pair_bounds S p).1.trans h)

end Source

end

end TotalColoring.Selection
