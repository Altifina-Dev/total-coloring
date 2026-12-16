import MultiSplit.Precision
import MultiSplit.FlowBounds
import MultiSplit.Dyadic

/-!
Prescribe the two families of row sums when rounding a constant
fraction. Integral circulation supplies a first dyadic approximation.
-/

namespace MultiTotal.Division

open Finset Factor

variable {W E T : Type} [Fintype W] [DecidableEq W] [Fintype T]

theorem fraction (F : Finset E) (l r : E → W) (X : Finset W) (target : W → ℕ)
    (a : T → E → ℝ) (cost : T → ℝ) (nn : ∀ i, 0 ≤ cost i)
    (half : ∀ A ⊆ F, (∀ x ∈ X, Even (row l A x).card ∧ Even (row r A x).card) →
      ∃ U ⊆ A, (∀ x ∈ X, 2 * (row l U x).card = (row l A x).card ∧
        2 * (row r U x).card = (row r A x).card) ∧
        ∀ i, |(∑ e ∈ U, a i e) - (∑ e ∈ A, a i e) / 2| ≤ cost i)
    {p : ℝ} (low : 0 ≤ p) (high : p ≤ 1)
    (prescribed : ∀ x ∈ X, p * (row l F x).card = target x ∧ p * (row r F x).card = target x) :
    ∃ U ⊆ F, (∀ x ∈ X, (row l U x).card = target x ∧ (row r U x).card = target x) ∧
      ∀ i, |(∑ e ∈ U, a i e) - p * ∑ e ∈ F, a i e| ≤ 2 * cost i + 1 := by
  obtain ⟨j,hj⟩ := precision F a
  let z (_ : E) := (2:ℝ)^j * p
  have pos : 0 ≤ (2:ℝ)^j := by positivity
  obtain ⟨f,bound,left,right,_⟩ := integral_rows F l r id id z (fun _ _ => mul_nonneg pos low)
  have box (e) (he : e ∈ F) : f e ≤ 2^j := by
    refine (bound e he).2.trans (Nat.ceil_le.mpr ?_)
    push_cast
    exact mul_le_of_le_one_right pos high
  have eq (b : E → W) (h : Rows F b z f) (x : W)
      (hx : p * (row b F x).card = target x) :
      ∑ e ∈ row b F x, f e = 2^j * target x := by
    apply h.exact
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← hx]
    ring
  obtain ⟨U,sub,rows,near⟩ := dyadic F l r X target a cost nn half f box
    (fun x hx => ⟨eq l left x (prescribed x hx).1,eq r right x (prescribed x hx).2⟩)
  refine ⟨U,sub,rows,fun i => ?_⟩
  have start := initial_error F p (a i) f (hj i) (fun e he =>
    round_error (mul_nonneg pos low) (bound e he))
  exact (abs_sub_le _ _ _).trans (add_le_add (near i) start)

end MultiTotal.Division
