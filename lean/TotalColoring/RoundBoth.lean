import TotalColoring.RoundSmall
import Mathlib.Data.Finset.Sum

/-! Two families of tests can share the same random bits. The number
of readers of a bit at most doubles, so one additional power of d
suffices for the combined family. -/

namespace TotalColoring.Round

open Finset

def Tests {I P : Type} [DecidableEq I] [DecidableEq P] (d p : ℕ) (C : ℝ)
    (all : Finset I) (U : I → Finset P) (f : I → (P → Bool) → ℝ) : Prop :=
  (∀ i ∈ all, ((U i).card : ℝ) ≤ C * d) ∧
  (∀ b, (all.filter fun i => b ∈ U i).card ≤ d ^ p) ∧
  (∀ i ∈ all, ∀ x y : P → Bool, (∀ j ∈ U i, x j = y j) → f i x = f i y) ∧
  (∀ i ∈ all, ∀ j ∈ U i, ∀ x y : P → Bool, (∀ k, k ≠ j → x k = y k) →
    |f i x - f i y| ≤ C)

theorem Tests.combine {I J P : Type} [DecidableEq I] [DecidableEq J] [DecidableEq P]
    {d p : ℕ} {C : ℝ} {A : Finset I} {B : Finset J} {U : I → Finset P} {W : J → Finset P}
    {f : I → (P → Bool) → ℝ} {g : J → (P → Bool) → ℝ}
    (a : Tests d p C A U f) (b : Tests d p C B W g) (hd : 2 ≤ d) :
    Tests d (p + 1) C (A.disjSum B) (Sum.elim U W) (Sum.elim f g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | j) h
    · exact a.1 i (inl_mem_disjSum.mp h)
    · exact b.1 j (inr_mem_disjSum.mp h)
  · intro z
    have eq : ((A.disjSum B).filter fun i => z ∈ Sum.elim U W i) =
        (A.filter fun i => z ∈ U i).disjSum (B.filter fun j => z ∈ W j) := by
      ext t
      cases t <;> simp
    rw [eq, card_disjSum, pow_succ]
    exact (Nat.add_le_add (a.2.1 z) (b.2.1 z)).trans
      ((mul_two _).ge.trans (Nat.mul_le_mul_left _ hd))
  · rintro (i | j) h
    · exact a.2.2.1 i (inl_mem_disjSum.mp h)
    · exact b.2.2.1 j (inr_mem_disjSum.mp h)
  · rintro (i | j) h
    · exact a.2.2.2 i (inl_mem_disjSum.mp h)
    · exact b.2.2.2 j (inr_mem_disjSum.mp h)

theorem both (p : ℕ) (C : ℝ) (pos : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {I J P : Type} [DecidableEq I] [DecidableEq J]
      [Fintype P] [DecidableEq P] (D : Selection.Source P Bool)
      {A : Finset I} {B : Finset J} {U : I → Finset P} {W : J → Finset P}
      {f : I → (P → Bool) → ℝ} {g : J → (P → Bool) → ℝ},
      Tests d p C A U f → Tests d p C B W g →
      ∃ x, (∀ i ∈ A, |f i x - D.law.avg (f i)| ≤ Split.err d) ∧
        ∀ j ∈ B, |g j x - D.law.avg (g j)| ≤ Split.err d := by
  obtain ⟨n, ready⟩ := simultaneous (p + 1) C pos
  refine ⟨max 2 n, ?_⟩
  intro d hd I J P _ _ _ _ D A B U W f g a b
  obtain ⟨two, large⟩ := max_le_iff.mp hd
  obtain ⟨size, few, depends, step⟩ := a.combine b two
  obtain ⟨x, ok⟩ := ready d large D (A.disjSum B) (Sum.elim U W) (Sum.elim f g)
    size few depends step
  exact ⟨x, fun i hi => ok (.inl i) (inl_mem_disjSum.mpr hi),
    fun j hj => ok (.inr j) (inr_mem_disjSum.mpr hj)⟩

end TotalColoring.Round
