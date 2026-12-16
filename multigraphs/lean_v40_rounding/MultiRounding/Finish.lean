import MultiRounding.Shorten

/-! Termination at lists of length one. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [Fintype V] [Fintype E] [DecidableEq E]
  [DecidableEq V] [DecidableEq C] {G : Graph V E} {F : C → Finset E}
  {w : C → E → ℝ} {b : C → V → ℝ} {T : Finset (Finset V)} {W : Finset (Finset E)}
  {X : Finset V} {d m p μ : ℕ} {L : ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem no_edges (H : SimpleGraph V) : Split.edges H ∅ = 0 := by
  have eq := Extraction.sum_degreeTo_self H ∅
  rw [sum_empty] at eq
  unfold Split.edges
  linarith only [eq]

omit [Fintype E] [DecidableEq E] [DecidableEq C] in
private theorem last_sum (M : C → Fin (2 ^ 0) → Finset E) (f : Finset E → ℝ) :
    listSum M f = ∑ c, f (M c 0) := by
  apply sum_congr rfl
  intro c _
  exact Fin.sum_univ_one (fun i => f (M c i))

theorem Accurate.finish {M : C → Fin (2 ^ m) → Finset E}
    (h : Accurate G F w b T W X d L m M) (r : Ready d (p+1) L)
    (halves : ∀ k : ℕ, 0 < k → HalfAt (d*k) p μ)
    (a : Conditions G F b T W X d p μ) :
    ∃ J : C → Finset E, (∀ c, J c ⊆ F c ∧ G.Matching (J c)) ∧
      (∀ S ∈ T, |(∑ c, losses (G.view (J c)) S) - goal b S| ≤ 17 * err d) ∧
      (∀ R ∈ W, |usage J R - target w R| ≤ 17 * err d) ∧
      ∀ S ⊆ X, (S.card : ℝ) ≤ L * d →
        |(∑ c, edges (G.view (J c)) S) - target w (G.inside S)| ≤
          7 * Real.sqrt L * eighth d * S.card := by
  induction m with
  | succ m ih =>
    obtain ⟨N, next⟩ := h.shorten r halves a
    exact ih next
  | zero =>
    refine ⟨fun c => M c 0, fun c => ⟨h.sub c 0, h.thin c 0⟩, ?_, ?_, ?_⟩
    · intro S hs
      have est := h.miss S hs
      rw [pow_zero, Nat.cast_one, one_mul, mul_one, last_sum] at est
      exact est.trans (by linarith only [r.one])
    · intro R hr
      have est := h.use R hr
      rw [pow_zero, Nat.cast_one, one_mul, mul_one, last_sum] at est
      exact est.trans (by linarith only [r.one])
    · intro S sub hs
      rcases eq_empty_or_nonempty S with empty | nonempty
      · subst S
        simp [target, Graph.inside, no_edges]
      have est := h.edge S sub hs
      rw [pow_zero, Nat.cast_one, one_mul, mul_one, last_sum] at est
      have low : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr nonempty
      have slack := mul_le_mul_of_nonneg_right r.big (Nat.cast_nonneg (α := ℝ) S.card)
      exact est.trans (by linarith only [low, slack])

end
end MultiTotal.Rounding
