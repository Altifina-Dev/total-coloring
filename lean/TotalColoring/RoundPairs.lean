import TotalColoring.RoundGramChange

/-! A nonzero inner product needs a common column. For symmetric
matrices this puts the second row within two steps of the first.
Count both orders of the pair at each row touched by a sign. -/

namespace TotalColoring.Round

open Finset
open scoped Classical
noncomputable section

variable {V P : Type} [Fintype V] [Fintype P]

def pairs (B : P → V → V → ℝ) : Finset (V × V) :=
  univ.filter fun xy => ∃ z i j, B i xy.1 z ≠ 0 ∧ B j xy.2 z ≠ 0

theorem outside_pairs (B : P → V → V → ℝ) {x y : V} (out : (x, y) ∉ pairs B)
    (f : P → Bool) : gram (signed B f) x y = 0 := by
  have witness (u z : V) (nz : signed B f u z ≠ 0) : ∃ i, B i u z ≠ 0 := by
    by_contra no
    have zero (i : P) : B i u z = 0 := by
      by_contra h
      exact no ⟨i, h⟩
    exact nz (by simp [signed, zero])
  apply sum_eq_zero
  intro z _
  by_contra nonzero
  obtain ⟨i, hi⟩ := witness x z (left_ne_zero_of_mul nonzero)
  obtain ⟨j, hj⟩ := witness y z (right_ne_zero_of_mul nonzero)
  exact out (mem_filter.mpr ⟨mem_univ _, z, i, j, hi, hj⟩)

theorem pairs_count [DecidableEq V] [DecidableEq P] (B : P → V → V → ℝ) {d p : ℕ}
    (hd : 2 ≤ d) (symm : ∀ i x y, B i x y = B i y x)
    (deg : ∀ x, (univ.filter fun z => ∃ i, B i x z ≠ 0).card ≤ d)
    (few : ∀ i, (univ.filter fun x => i ∈ touches B x).card ≤ d ^ p) (i : P) :
    ((pairs B).filter fun xy => i ∈ touches B xy.1 ∪ touches B xy.2).card ≤ d ^ (p + 3) := by
  let J (x : V) := univ.filter fun z => ∃ j, B j x z ≠ 0
  let D (x : V) := (J x).biUnion J
  let T (x : V) := ((D x).image (fun y => (x, y))) ∪ ((D x).image (fun y => (y, x)))
  let X := univ.filter fun x => i ∈ touches B x
  have reach (x y z : V) (j k : P) (hj : B j x z ≠ 0) (hk : B k y z ≠ 0) : y ∈ D x := by
    rw [symm k y z] at hk
    exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, j, hj⟩,
      mem_filter.mpr ⟨mem_univ _, k, hk⟩⟩
  have two (x : V) : (D x).card ≤ d ^ 2 := by
    calc
      _ ≤ ∑ z ∈ J x, (J z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ J x, d := sum_le_sum fun z _ => deg z
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, pow_two]
        exact Nat.mul_le_mul_right d (deg x)
  have size (x : V) : (T x).card ≤ d ^ 3 := by
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add (card_image_le.trans (two x)) (card_image_le.trans (two x))).trans ?_
    rw [← two_mul, pow_succ d 2, mul_comm (d ^ 2)]
    exact Nat.mul_le_mul_right _ hd
  have sub : ((pairs B).filter fun xy => i ∈ touches B xy.1 ∪ touches B xy.2) ⊆ X.biUnion T := by
    rintro ⟨x, y⟩ h
    obtain ⟨pair, touch⟩ := mem_filter.mp h
    obtain ⟨z, j, k, hj, hk⟩ := (mem_filter.mp pair).2
    rcases mem_union.mp touch with hx | hy
    · exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩,
        mem_union.mpr (.inl (mem_image_of_mem _ (reach x y z j k hj hk)))⟩
    · exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩,
        mem_union.mpr (.inr (mem_image_of_mem _ (reach y x z k j hk hj)))⟩
  calc
    _ ≤ (X.biUnion T).card := card_le_card sub
    _ ≤ ∑ x ∈ X, (T x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ X, d ^ 3 := sum_le_sum fun x _ => size x
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, pow_add]
      exact Nat.mul_le_mul_right _ (few i)

end
end TotalColoring.Round
