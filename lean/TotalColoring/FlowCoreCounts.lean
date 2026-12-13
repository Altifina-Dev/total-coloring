import TotalColoring.FlowCoreEnds

/-! Each outcome contributes to at most one core test in its
own color and at most one across the entire palette. -/

namespace TotalColoring.Flow

open Finset
open scoped Classical

private theorem single_price {J : Type} [Fintype J] (k : J → ℕ) (H : J → Prop)
    (low : ∀ j, 9 ≤ k j) (one : ∀ i j, H i → H j → i = j) :
    (∑ j, if H j then (1 / 2 : ℝ) ^ k j else 0) ≤ 1 / 256 := by
  by_cases hit : ∃ j, H j
  · obtain ⟨j, hj⟩ := hit
    rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj]
    · refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (low j)).trans ?_
      norm_num
    exact fun i _ ne => ite_eq_right fun hi => ne (one i j hi hj)
  push Not at hit
  simp [hit]

variable {V C : Type} [Fintype C] [Fintype V] {S : C → Finset V} {n : ℕ}

theorem Table.core_counts (T : Table S n) (K : Finset (Finset V)) (k l : ↥K → ℕ)
    {u : ℝ} (sep : (K : Set (Finset V)).PairwiseDisjoint id) (cap : T.EndCap u)
    (kp : ∀ X, 9 ≤ k X) (lp : ∀ X, 9 ≤ l X)
    (one : ∀ X : K, 12 * (X.val.card * u) ≤ k X)
    (all : ∀ X : K, 12 * (Fintype.card C * X.val.card * u) ≤ l X) :
    Counts T.law (1 / 128) (CoreCounts K k l) := by
  have unique (X Y : K) (y : V) (left : y ∈ X.val) (right : y ∈ Y.val) : X = Y := by
    apply Subtype.ext
    exact by_contra fun ne => disjoint_left.mp (sep X.property Y.property ne) left right
  have colors : Counts T.law (1 / 256)
      (fun x => ∀ X : K, ∀ c, (coreColor x X.val c).card ≤ k X) := by
    let H (r : ↥K × C) (i : Index S) (a : Pick V n) :=
      i.1 = r.2 ∧ a.2.isSome ∧ a.1 ∈ r.1.val
    refine ⟨↥K × C, inferInstance, H, fun r => k r.1, fun r => r.1.val.card * u,
      fun r => T.core_color_mass cap r.1.val r.2,
      fun r => lt_of_lt_of_le (by decide : 0 < 9) (kp r.1), fun r => one r.1,
      ?_, ?_⟩
    · intro i a _
      refine single_price (fun r : ↥K × C => k r.1) (fun r => H r i a) (fun r => kp r.1) ?_
      intro r s left right
      exact Prod.ext (unique r.1 s.1 a.1 left.2.2 right.2.2) (left.1.symm.trans right.1)
    intro x _ ok X c
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (ok (X, c))
    ext i
    simp [coreColor, H]
  have palette : Counts T.law (1 / 256)
      (fun x => ∀ X : K, (coreAll x X.val).card ≤ l X) := by
    let H (X : K) (_ : Index S) (a : Pick V n) := a.2.isSome ∧ a.1 ∈ X.val
    refine ⟨↥K, inferInstance, H, l, fun X => Fintype.card C * X.val.card * u,
      fun X => T.core_total_mass cap X.val,
      fun X => lt_of_lt_of_le (by decide : 0 < 9) (lp X), all,
      ?_, ?_⟩
    · intro i a _
      exact single_price l (fun X => H X i a) lp fun X Y left right =>
        unique X Y a.1 left.2 right.2
    intro x _ ok X
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (ok X)
    ext i
    simp [coreAll, H]
  rw [show (1 : ℝ) / 128 = 1 / 256 + 1 / 256 by norm_num]
  exact colors.add palette

end TotalColoring.Flow
