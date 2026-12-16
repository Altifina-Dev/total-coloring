import TotalColoring.RoundJoining

/-! Only the rows and columns indexed by X contribute to the induced
edge tests in Lemma 14.5. Multiplicity increases the change allowed
for one sign. The row sums still give the same mean Gram bound. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Selection
open scoped Classical
noncomputable section

variable {V P : Type}

def mask [DecidableEq V] (X : Finset V) (B : P → V → V → ℝ) (i : P) (x y : V) :=
  if x ∈ X ∧ y ∈ X then B i x y else 0

theorem signed_mask [DecidableEq V] [Fintype P] (X : Finset V) (B : P → V → V → ℝ)
    (f : P → Bool) (x y : V) :
    signed (mask X B) f x y = if x ∈ X ∧ y ∈ X then signed B f x y else 0 := by
  by_cases xy : x ∈ X ∧ y ∈ X <;> simp [signed, mask, xy]

section Gram

variable [Fintype V] [Fintype P] [DecidableEq P]
  {B : P → V → V → ℝ} {d p μ : ℕ} {k C : ℝ}

private theorem gram_tests [DecidableEq V] (h : MatrixBounds B d p ((μ:ℝ) * k))
    (hd : 2 ≤ d) (hc : 8 * (μ:ℝ) ≤ C) (mp : 1 ≤ μ) (kp : 0 < k) :
    Tests d (p + 3) C (pairs B) (axes B) (scaled B k) := by
  have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
  refine ⟨?_, pairs_count B hd h.symm h.degree h.support, ?_, ?_⟩
  · intro xy _
    have bound : (axes B xy).card ≤ 2 * d := by
      unfold axes
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (h.localSize _) (h.localSize _))
    exact (show ((axes B xy).card : ℝ) ≤ 2 * d by exact_mod_cast bound).trans
      (mul_le_mul_of_nonneg_right (by linarith only [one,hc]) (Nat.cast_nonneg _))
  · intro xy _ f g agree
    unfold scaled
    rw [gram_depends B _ _ f g agree]
  · intro xy _ i _ f g agree
    unfold scaled
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr kp)]
    calc
      _ ≤ k⁻¹ * (8 * ((μ:ℝ) * k)) :=
        mul_le_mul_of_nonneg_left (gram_change B (by positivity) h.row h.entry
          i f g agree _ _) (by positivity)
      _ = 8 * (μ:ℝ) := by field_simp
      _ ≤ C := hc

private theorem gram_control {K : ℝ} (h : MatrixBounds B d p K) (kp : 0 < k)
    (f : P → Bool) (close : ∀ i ∈ pairs B,
      |scaled B k i f - (Divide.fair P).law.avg (scaled B k i)| ≤ Split.err d)
    (S : Finset V) :
    |∑ x ∈ S, ∑ y ∈ S, signed B f x y| ≤
      (Real.sqrt (2 * d) + Real.sqrt (S.card * (k * Split.err d))) * S.card := by
  let W := fun x y => (Divide.fair P).law.avg (fun g => gram (signed B g) x y)
  have nn : 0 ≤ k * Split.err d := by unfold Split.err; positivity
  refine gram_bound _ W (by positivity) nn (mean_gram B h.symm h.row h.total) ?_ S
  intro x y
  by_cases test : (x,y) ∈ pairs B
  · have z := close (x,y) test
    change |k⁻¹ * gram (signed B f) x y -
      (Divide.fair P).law.avg (fun g => k⁻¹ * gram (signed B g) x y)| ≤ Split.err d at z
    rw [Law.avg_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr kp)] at z
    exact (inv_mul_le_iff₀ kp).mp z
  · have z : W x y = 0 := by
      simp only [W, outside_pairs B test, Law.avg_const]
    rw [outside_pairs B test, z, sub_zero, abs_zero]
    exact nn

end Gram

theorem signs (p μ : ℕ) (C : ℝ) (hc : 8 * (μ:ℝ) ≤ C) (mp : 1 ≤ μ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V P I : Type} [Fintype V] [DecidableEq V]
      [Fintype P] [DecidableEq P] [DecidableEq I] {B : P → V → V → ℝ} {k : ℝ}
      {A : Finset I} {U : I → Finset P} {F : I → (P → Bool) → ℝ} (X : Finset V),
      0 < k → MatrixBounds (mask X B) d p ((μ:ℝ) * k) → Tests d (p + 3) C A U F →
      ∃ f, (∀ i ∈ A, |F i f - (Divide.fair P).law.avg (F i)| ≤ Split.err d) ∧
        ∀ S ⊆ X, |∑ x ∈ S, ∑ y ∈ S, signed B f x y| ≤
          (Real.sqrt (2 * d) + Real.sqrt (S.card * (k * Split.err d))) * S.card := by
  have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
  obtain ⟨D, ready⟩ := both (p + 3) C (by linarith only [one,hc])
  refine ⟨max D 2, ?_⟩
  intro d hd V P I _ _ _ _ _ B k A U F X kp h tests
  obtain ⟨large, two⟩ := max_le_iff.mp hd
  obtain ⟨f, good, close⟩ := ready d large (Divide.fair P) tests (gram_tests h two hc mp kp)
  refine ⟨f, good, fun S sub => ?_⟩
  have same : (∑ x ∈ S, ∑ y ∈ S, signed (mask X B) f x y) =
      ∑ x ∈ S, ∑ y ∈ S, signed B f x y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [signed_mask, sub hx, sub hy, and_self, ite_true]
  rw [← same]
  exact gram_control h kp f close S

private theorem mask_touches [DecidableEq V] [Fintype P]
    (X : Finset V) (B : P → V → V → ℝ) (x : V) :
    touches (mask X B) x ⊆ touches B x := by
  intro i hi
  obtain ⟨y,ne⟩ := (mem_touches _ _ _).mp hi
  exact (mem_touches _ _ _).mpr ⟨y, fun eq => ne (by simp [mask,eq])⟩

theorem matrix_delta {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (A B : SimpleGraph (I × V)) (k : ℕ) (X : Finset V) {d p μ : ℕ}
    (two : 2 ≤ d) (a : Layered A) (b : Layered B) (ha : Thin A) (hb : Thin B)
    (count : 2 * Fintype.card I ≤ d)
    (entry : ∀ x ∈ X, ∀ y ∈ X, load A B x y ≤ μ*k)
    (size : ∀ c : (chain A B).ConnectedComponent,
      (univ.filter fun z => mark A B z = c).card ≤ d^9) :
    MatrixBounds (mask X (delta A B)) d (p+9) ((μ:ℝ)*k) := by
  have shrink (i) (x y : V) :
      |mask X (delta A B) i x y| ≤ |delta A B i x y| := by
    unfold mask
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x y
    simp only [mask, delta_symm A B i x y, and_comm]
  · intro i x
    exact (sum_le_sum (fun y _ => shrink i x y)).trans (delta_row A B a b ha hb i x)
  · intro x
    refine (sum_le_sum (fun i _ => sum_le_sum (fun y _ => shrink i x y))).trans ?_
    exact (delta_total A B ha hb x).trans (by exact_mod_cast count)
  · intro f x y
    rw [signed_mask]
    split
    · next xy =>
        exact (delta_entry A B f x y).trans (by exact_mod_cast entry x xy.1 y xy.2)
    · rw [abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro x
    refine (card_le_card ?_).trans ((delta_degree A B ha hb x).trans count)
    intro y hy
    obtain ⟨i,ne⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,i,fun eq => ne (by simp [mask,eq])⟩
  · intro x
    exact (card_le_card (mask_touches X (delta A B) x)).trans
      ((delta_local A B x).trans (by omega))
  · intro c
    refine (card_le_card ?_).trans ((delta_support A B c).trans
      ((size c).trans (Nat.pow_le_pow_right (by omega) (by omega))))
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,mask_touches X (delta A B) x (mem_filter.mp hx).2⟩

end
end MultiTotal.Rounding
