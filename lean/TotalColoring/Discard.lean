import TotalColoring.Telescope

/-! The symmetric deletion of large terminal weights in Section 7. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S W : Finset V} {M R K : Matrix V V ℝ} {good : V → Prop}
    {σ t δ b p a N c k L : ℝ}

namespace JumpData

variable (h : JumpData S M R K good σ t δ b p)
  (e : Expansion S W M (R + K) p a N c k L)

include h e

theorem row_spread (n : ℕ) (x : V) {U : Finset V} (sub : U ⊆ S) :
    L * ((∑ y ∈ U, flow S M R K σ t n x y) - σ * n * (U.card * (2 * a) + k * p)) ≤
      σ * p := by
  classical
  let A := damped R K σ t
  let f (z : V) := M z x
  have pos : ∀ i, 0 ≤ f i := fun i => h.match_nn i x
  have mass : ∑ i, f i ≤ 1 := by simpa only [f, h.matching.flip x] using h.match_le x
  have cap (y : V) : advance M A f y ≤ p :=
    h.matching.apply_cap h.cap_nn (point_cap A h.cap_nn
      (fun z w => (h.reduced_le z w).trans (e.cap z w)) pos mass) y
  have sq : normSq (advance M A f) ≤ p := by
    calc
      _ ≤ ∑ y, p * advance M A f y := by
        apply sum_le_sum
        intro y _
        rw [sq]
        exact mul_le_mul_of_nonneg_right (cap y) (h.advance_pos pos y)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right h.cap_nn ((h.advance_mass pos).trans mass)
  have tail := (h.telescope e n (h.advance_pos pos) ((h.advance_mass pos).trans mass) sub).trans sq
  have eq : (∑ y ∈ U, flow S M R K σ t n x y) =
      σ * ∑ y ∈ U, advance M A (trail M A n (advance M A f)) y := by
    have sym := kept_symmetric M A h.match_sym h.jump_sym n
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    have flip : kept M A n x y = kept M A n y x :=
      congrArg (fun B : Matrix V V ℝ => B y x) sym
    have step : kept M A n y x = advance M A (trail M A n (advance M A f)) y :=
      congrFun (kept_column M A n x) y
    change kept M A n x y * rate S R σ t y = _
    rw [flip, step, rate, ite_eq_left (sub hy), mul_comm]
  rw [eq]
  dsimp only [A] at *
  linarith only [mul_le_mul_of_nonneg_left tail h.stop_pos.le]

/-- With the baseline at most a fifth of T, the total discarded mass is
at most five fourths of the error bound from row_spread. -/
theorem discard_heavy (n : ℕ) (x : V) {T τ : ℝ} (base : 5 * σ * n * (2 * a) ≤ T)
    (budget : 5 * (σ * p + L * σ * n * k * p) ≤ 4 * L * τ) :
    ∑ y ∈ S.filter (fun y => T < flow S M R K σ t n x y), flow S M R K σ t n x y ≤ τ := by
  let U := S.filter fun y => T < flow S M R K σ t n x y
  have large : (U.card : ℝ) * T ≤ ∑ y ∈ U, flow S M R K σ t n x y := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => (mem_filter.mp hy).2.le
  have flat := (mul_le_mul_of_nonneg_left base (Nat.cast_nonneg (α := ℝ) U.card)).trans large
  have spread := h.row_spread e n x (show U ⊆ S from filter_subset _ _)
  change ∑ y ∈ U, flow S M R K σ t n x y ≤ τ
  apply le_of_mul_le_mul_left _ e.loss
  linarith only [mul_le_mul_of_nonneg_left flat e.loss.le, budget, spread]

end JumpData

end TotalColoring.StoppedWalk
