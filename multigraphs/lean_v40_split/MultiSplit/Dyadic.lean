import MultiTotalNext.RoundOrient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic rounding in Lemma 14.2. At each step, only the odd
numerators require a choice. The two sets of row sums remain exact.
The discrepancy estimate keeps the numerator unnormalized until
the final division. -/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical

variable {E W T : Type}

/-- Count the last binary digit on one row. -/
private theorem digit_row {F U : Finset E} (sub : U ⊆ F) (l : E → W) (x : W)
    {f g : E → ℕ} {c : ℕ} (decomp : ∀ e ∈ F, f e = c * g e + if e ∈ U then 1 else 0) :
    (∑ e ∈ row l F x, f e) = c * (∑ e ∈ row l F x, g e) + (row l U x).card := by
  have eq : (row l F x).filter (fun e => e ∈ U) = row l U x := by
    ext e
    simp only [row, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  have sum : (∑ e ∈ row l F x, f e) =
      ∑ e ∈ row l F x, (c * g e + if e ∈ U then 1 else 0) :=
    sum_congr rfl fun e he => decomp e (filter_subset _ _ he)
  rw [sum, sum_add_distrib, ← mul_sum, ← sum_filter, eq]
  simp

private theorem digit_value {F U : Finset E} (sub : U ⊆ F) (a : E → ℝ)
    {f g : E → ℕ} {c : ℕ} (decomp : ∀ e ∈ F, f e = c * g e + if e ∈ U then 1 else 0) :
    (∑ e ∈ F, a e * (f e : ℝ)) = c * (∑ e ∈ F, a e * (g e : ℝ)) + ∑ e ∈ U, a e := by
  have eq : (∑ e ∈ U, a e) = ∑ e ∈ F, if e ∈ U then a e else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
  rw [eq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [decomp e he, Nat.cast_add, Nat.cast_mul]
  split <;> simp only [Nat.cast_one, Nat.cast_zero] <;> ring

variable (F : Finset E) (l r : E → W) (X : Finset W) (target : W → ℕ)
    (a : T → E → ℝ) (cost : T → ℝ) (nn : ∀ i, 0 ≤ cost i)
    (halve : ∀ A ⊆ F, (∀ x ∈ X, Even (row l A x).card ∧ Even (row r A x).card) →
      ∃ U ⊆ A, (∀ x ∈ X, 2 * (row l U x).card = (row l A x).card ∧
        2 * (row r U x).card = (row r A x).card) ∧
        ∀ i, |(∑ e ∈ U, a i e) - (∑ e ∈ A, a i e) / 2| ≤ cost i)

include halve in
theorem dyadic_numerator {j : ℕ} (f : E → ℕ) (box : ∀ e ∈ F, f e ≤ 2 ^ j)
    (rows : ∀ x ∈ X, (∑ e ∈ row l F x, f e) = 2 ^ j * target x ∧
      (∑ e ∈ row r F x, f e) = 2 ^ j * target x) :
    ∃ U ⊆ F, (∀ x ∈ X, (row l U x).card = target x ∧ (row r U x).card = target x) ∧
      ∀ i, |2 ^ j * (∑ e ∈ U, a i e) - ∑ e ∈ F, a i e * (f e : ℝ)| ≤
        2 * cost i * (2 ^ j - 1) := by
  induction j generalizing f with
  | zero =>
    let U := F.filter fun e => f e = 1
    have sub : U ⊆ F := filter_subset _ _
    have decomp (e) (he : e ∈ F) : f e = 0 * f e + if e ∈ U then 1 else 0 := by
      have b : f e ≤ 1 := box e he
      simp only [U, mem_filter, he, true_and]
      split <;> omega
    refine ⟨U, sub, fun x hx => ?_, fun i => ?_⟩
    · have eq := rows x hx
      rw [digit_row sub l x decomp, digit_row sub r x decomp] at eq
      simpa only [zero_mul, zero_add, pow_zero, one_mul] using eq
    · rw [digit_value sub (a i) decomp]
      simp
  | succ j ih =>
    let A := F.filter fun e => f e % 2 = 1
    let q := fun e => f e / 2
    have sub : A ⊆ F := filter_subset _ _
    have decomp (e) (he : e ∈ F) : f e = 2 * q e + if e ∈ A then 1 else 0 := by
      simp only [q, A, mem_filter, he, true_and]
      split <;> omega
    have data (s : E → W) (x : W) (h : (∑ e ∈ row s F x, f e) = 2 ^ (j+1) * target x) :
        2 * (∑ e ∈ row s F x, q e) + (row s A x).card = 2 * (2 ^ j * target x) := by
      rwa [digit_row sub s x decomp, pow_succ', mul_assoc] at h
    have even (s : E → W) (x : W) (h : (∑ e ∈ row s F x, f e) = 2 ^ (j+1) * target x) :
        Even (row s A x).card := by
      have := data s x h
      exact ⟨2 ^ j * target x - (∑ e ∈ row s F x, q e), by omega⟩
    obtain ⟨U, usub, half, error⟩ := halve A sub fun x hx =>
      ⟨even l x (rows x hx).1, even r x (rows x hx).2⟩
    let g (e) := q e + if e ∈ U then 1 else 0
    have split_g (e) (_ : e ∈ F) : g e = 1 * q e + if e ∈ U then 1 else 0 := by
      rw [one_mul]
    have bound (e) (he : e ∈ F) : g e ≤ 2 ^ j := by
      have b := box e he
      rw [pow_succ] at b
      unfold g q
      split
      · next h =>
          have odd := (mem_filter.mp (usub h)).2
          omega
      · omega
    have kept (s : E → W) (x : W) (h : (∑ e ∈ row s F x, f e) = 2 ^ (j+1) * target x)
        (eq : 2 * (row s U x).card = (row s A x).card) :
        (∑ e ∈ row s F x, g e) = 2 ^ j * target x := by
      rw [digit_row (usub.trans sub) s x split_g, one_mul]
      have := data s x h
      omega
    obtain ⟨B, bsub, exactRows, near⟩ := ih g bound fun x hx =>
      ⟨kept l x (rows x hx).1 (half x hx).1, kept r x (rows x hx).2 (half x hx).2⟩
    refine ⟨B, bsub, exactRows, fun i => ?_⟩
    have old := near i
    rw [digit_value (usub.trans sub) (a i) split_g, Nat.cast_one, one_mul] at old
    rw [digit_value sub (a i) decomp, Nat.cast_ofNat, pow_succ, abs_le]
    obtain ⟨lo, hi⟩ := abs_le.mp old
    obtain ⟨down, up⟩ := abs_le.mp (error i)
    constructor <;> linarith only [lo, hi, down, up]

include nn halve in
/-- Round dyadic edge weights simultaneously on the two prescribed
families of rows. The number of tests need not be finite. -/
theorem dyadic {j : ℕ} (f : E → ℕ) (box : ∀ e ∈ F, f e ≤ 2 ^ j)
    (rows : ∀ x ∈ X, (∑ e ∈ row l F x, f e) = 2 ^ j * target x ∧
      (∑ e ∈ row r F x, f e) = 2 ^ j * target x) :
    ∃ U ⊆ F, (∀ x ∈ X, (row l U x).card = target x ∧ (row r U x).card = target x) ∧
      ∀ i, |(∑ e ∈ U, a i e) - (∑ e ∈ F, a i e * (f e : ℝ)) / 2 ^ j| ≤ 2 * cost i := by
  obtain ⟨U, sub, exactRows, near⟩ := dyadic_numerator F l r X target a cost halve f box rows
  refine ⟨U, sub, exactRows, fun i => ?_⟩
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  have pos : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨lo, hi⟩ := abs_le.mp (near i)
  constructor
  · rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ pos]
    linarith only [lo, nn i]
  · rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ pos]
    linarith only [hi, nn i]

end MultiTotal.Division
