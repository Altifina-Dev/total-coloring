import TotalColoring.RoundPairs
import TotalColoring.RoundBoth

/-! The same signs control the misses and the change in all induced
edge counts. Here the scale d denotes the product of the original
degree bound and the current list length k. The matrices are in
counts, before division by k. -/

namespace TotalColoring.Round

open Finset Split Selection
open scoped Classical
noncomputable section

variable {V P : Type} [Fintype V] [Fintype P] [DecidableEq P]
    {B : P → V → V → ℝ} {d p : ℕ} {k C : ℝ}

structure MatrixBounds (B : P → V → V → ℝ) (d p : ℕ) (k : ℝ) : Prop where
  symm : ∀ i x y, B i x y = B i y x
  row : ∀ i x, ∑ y, |B i x y| ≤ 2
  total : ∀ x, ∑ i, ∑ y, |B i x y| ≤ d
  entry : ∀ f x y, |signed B f x y| ≤ k
  degree : ∀ x, (univ.filter fun z => ∃ i, B i x z ≠ 0).card ≤ d
  localSize : ∀ x, (touches B x).card ≤ d
  support : ∀ i, (univ.filter fun x => i ∈ touches B x).card ≤ d ^ p

def scaled (B : P → V → V → ℝ) (k : ℝ) (xy : V × V) (f : P → Bool) :=
  k⁻¹ * gram (signed B f) xy.1 xy.2

def axes (B : P → V → V → ℝ) (xy : V × V) := touches B xy.1 ∪ touches B xy.2

variable [DecidableEq V]

theorem MatrixBounds.tests (h : MatrixBounds B d p k) (hd : 2 ≤ d) (hc : 8 ≤ C) (kp : 0 < k) :
    Tests d (p + 3) C (pairs B) (axes B) (scaled B k) := by
  refine ⟨?_, pairs_count B hd h.symm h.degree h.support, ?_, ?_⟩
  · intro xy _
    have bound : (axes B xy).card ≤ 2 * d := by
      unfold axes
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (h.localSize _) (h.localSize _))
    exact (show ((axes B xy).card : ℝ) ≤ 2 * d by exact_mod_cast bound).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · intro xy _ f g agree
    unfold scaled
    rw [gram_depends B _ _ f g agree]
  · intro xy _ i _ f g agree
    unfold scaled
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr kp)]
    calc
      _ ≤ k⁻¹ * (8 * k) :=
        mul_le_mul_of_nonneg_left (gram_change B kp.le h.row h.entry i f g agree _ _) (by positivity)
      _ = 8 := by field_simp
      _ ≤ C := hc

omit [DecidableEq V] in
theorem MatrixBounds.control (h : MatrixBounds B d p k) (kp : 0 < k) (f : P → Bool)
    (close : ∀ i ∈ pairs B,
      |scaled B k i f - (Divide.fair P).law.avg (scaled B k i)| ≤ err d)
    (U : Finset V) :
    |∑ x ∈ U, ∑ y ∈ U, signed B f x y| ≤
      (Real.sqrt (2 * d) + Real.sqrt (U.card * (k * err d))) * U.card := by
  let W := fun x y => (Divide.fair P).law.avg (fun g => gram (signed B g) x y)
  have nn : 0 ≤ k * err d := by unfold err; positivity
  refine gram_bound _ W (by positivity) nn (mean_gram B h.symm h.row h.total) ?_ U
  intro x y
  by_cases test : (x,y) ∈ pairs B
  · have z := close (x,y) test
    change |k⁻¹ * gram (signed B f) x y -
      (Divide.fair P).law.avg (fun g => k⁻¹ * gram (signed B g) x y)| ≤ err d at z
    rw [Law.avg_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr kp)] at z
    exact (inv_mul_le_iff₀ kp).mp z
  · have z : W x y = 0 := by
      simp only [W, outside_pairs B test, Law.avg_const]
    rw [outside_pairs B test, z, sub_zero, abs_zero]
    exact nn

theorem signs (p : ℕ) (C : ℝ) (hc : 8 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V P I : Type} [Fintype V] [DecidableEq V]
      [Fintype P] [DecidableEq P] [DecidableEq I] {B : P → V → V → ℝ} {k : ℝ}
      {A : Finset I} {U : I → Finset P} {F : I → (P → Bool) → ℝ},
      0 < k → MatrixBounds B d p k → Tests d (p + 3) C A U F →
      ∃ f, (∀ i ∈ A, |F i f - (Divide.fair P).law.avg (F i)| ≤ err d) ∧
        ∀ S : Finset V, |∑ x ∈ S, ∑ y ∈ S, signed B f x y| ≤
          (Real.sqrt (2 * d) + Real.sqrt (S.card * (k * err d))) * S.card := by
  obtain ⟨D, ready⟩ := both (p + 3) C (by linarith)
  refine ⟨max D 2, ?_⟩
  intro d hd V P I _ _ _ _ _ B k A U F kp h tests
  obtain ⟨large, two⟩ := max_le_iff.mp hd
  obtain ⟨f, good, close⟩ := ready d large (Divide.fair P) tests (h.tests two hc kp)
  exact ⟨f, good, h.control kp f close⟩

end
end TotalColoring.Round
