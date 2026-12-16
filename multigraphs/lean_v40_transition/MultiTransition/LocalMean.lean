import MultiTransition.Local

/-! The trim error enters a local selection only once. The deficit in
the pooled edge probability costs at most one when the test reads at
most the working degree and the number of factors is at most n. -/

namespace MultiTotal.Transition

open Finset Division TotalColoring.Split

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {k q N g : ℕ} {z : ℝ} {A : Finset E} {F : Fin q → Finset E}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}

theorem local_bound (s : T.Selection F k N H W U) (h : T.Supply A F k)
    (f : Finset E → ℕ) (test : ∃ D ∈ W, ∀ B ⊆ A, f B = (D ∩ B).card)
    (trim : |(f (univ.biUnion F):ℝ) - ((q*k:ℕ):ℝ)/g * f A| ≤ a₁ p z)
    (kp : 0 < k) (gp : 0 < g) (qn : q ≤ T.n) (np : 0 < T.n)
    (zp : 0 < z) (cap : f A ≤ g) :
    |(f (univ.biUnion s.kept):ℝ) - (q:ℝ)/g * f A| ≤ 17 * err T.D + (a₁ p z + 1) := by
  have en : 0 ≤ a₁ p z := by unfold a₁ a₀; positivity
  have pooled := pool_error (r := (1-1/(T.n:ℝ))/k) kp gp np en rfl trim
  have bias : (q:ℝ) * |(f A:ℝ)| / (T.n*g) ≤ 1 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ (by positivity),one_mul]
    exact mul_le_mul (Nat.cast_le.mpr qn) (Nat.cast_le.mpr cap)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have one : (1:ℝ) ≤ k := by exact_mod_cast kp
  have mean := pooled.trans (add_le_add (div_le_self en one) bias)
  exact (abs_sub_le _ _ _).trans (add_le_add (local_selection s h f test) mean)

end MultiTotal.Transition
