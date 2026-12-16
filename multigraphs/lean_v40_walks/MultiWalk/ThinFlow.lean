import MultiWalk.Flow

/-!
## Lemma 9.4 after deleting protected jump edges

The energy and domination estimates use the full jump matrix Q.
The positive paths use the smaller matrix, so a deleted jump is
never needed to realize a path.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {M A R K Q : Matrix V V ℝ}
    {T S : Finset V} {h d : ℕ} {g γ l : ℝ}

/-- Entrywise domination propagates through all powers on nonnegative vectors. -/
theorem power_compare (jump : Kernel A) (le : ∀ x y, A x y ≤ Q x y)
    (f : V → ℝ) (nn : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∀ x, 0 ≤ ((A ^ n) *ᵥ f) x ∧ ((A ^ n) *ᵥ f) x ≤ ((Q ^ n) *ᵥ f) x := by
  induction n with
  | zero => simp [nn]
  | succ n ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    intro x
    refine ⟨jump.positive (fun y => (ih y).1) x, sum_le_sum fun y _ => ?_⟩
    exact mul_le_mul (le x y) (ih y).2 (ih y).1 ((jump.nn x y).trans (le x y))

theorem Energy.thin (energy : Energy Q T h d g γ l) (jump : Kernel A)
    (le : ∀ x y, A x y ≤ Q x y) : Energy A T h d g γ l := by
  intro X sub
  let f (x : V) : ℝ := if x ∈ X then 1 else 0
  have nn (x : V) : 0 ≤ f x := by unfold f; split <;> norm_num
  have cmp (n : ℕ) : normSq ((A ^ n) *ᵥ f) ≤ normSq ((Q ^ n) *ᵥ f) := by
    refine sum_le_sum fun x _ => ?_
    obtain ⟨pos, bound⟩ := power_compare jump le f nn n x
    exact pow_le_pow_left₀ pos bound 2
  obtain ⟨first, last⟩ := energy X sub
  have one := cmp 1
  rw [pow_one, pow_one] at one
  exact ⟨one.trans first, (cmp h).trans last⟩

private theorem path_compare (matching : Kernel M) (jump : Kernel A)
    (le : ∀ x y, A x y ≤ Q x y) (n : ℕ) (B : Finset V) (x y : V) (j : Jumps V n) :
    weight M A n B x y j ≤ weight M Q n B x y j := by
  induction n generalizing B x with
  | zero => rfl
  | succ n ih =>
    rw [weight, weight]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le _ _) (avoid_nonneg matching _ _ _))
      (ih _ _ _) (weight_nn matching jump _ _ _ _ _)
      (mul_nonneg (avoid_nonneg matching _ _ _) ((jump.nn _ _).trans (le _ _)))

theorem pairWeight_mono (matching : Kernel M) (jump : Kernel A)
    (le : ∀ x y, A x y ≤ Q x y) (n : ℕ) (x y : V) (r : PairRoute V n) :
    pairWeight A M n x y r ≤ pairWeight Q M n x y r := by
  unfold pairWeight
  exact mul_le_mul_of_nonneg_left (mul_le_mul (le _ _)
    (path_compare matching jump le _ _ _ _ _) (weight_nn matching jump _ _ _ _ _)
    ((jump.nn _ _).trans (le _ _))) (by positivity)

variable {σ t δ b p : ℝ} {good : V → Prop}

/-- Only the surviving jump matrix must satisfy the hypotheses for path
validity. The original matrix controls all allocated path weights. -/
theorem thin_flow_lemma (data : JumpData S M R K good σ t δ b p) (T : Finset V)
    (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l) (gn : 0 ≤ g) (hp : 0 < h)
    (cap : ∀ x y, (R + K) x y ≤ p) (diag : ∀ z, M z z = 0)
    (missed : ∀ z, ¬ good z → ∀ w, M z w = 0)
    (loss : (flowLength γ l h : ℝ) *
      (2 * δ + b * p + 4 * p * flowLength γ l h) ≤ 1 / 4)
    (le : ∀ x y, (R + K) x y ≤ Q x y) (energy : Energy Q T h d g γ l) :
    ∃ w, TotalColoring.Flow.Allocated T (pairWeight Q M (flowLength γ l h))
      w (2048 * g / (l * d)) ∧
      ∀ x y r, 0 < w x y r → Valid T good (R + K) M x y r := by
  obtain ⟨w, ok, routes⟩ := flow_lemma data T dp gp lp gn hp cap diag missed loss
    (energy.thin data.original le)
  refine ⟨w, ⟨ok.nn, ?_, ok.off, ok.row, ok.col⟩, routes⟩
  intro x y r
  exact (ok.bound x y r).trans (mul_le_mul_of_nonneg_left
    (pairWeight_mono data.matching data.original le _ x y r) (by norm_num))

end
end MultiTotal.Walk
