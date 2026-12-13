import TotalColoring.RoundInvariant

/-! At length one, read the remaining matching in each list.
For nonempty vertex sets the additive unit fits into the edge budget. -/

namespace TotalColoring.Round

open Finset
open scoped Classical

variable {V C : Type} [Fintype C]

private theorem no_edges (G : SimpleGraph V) : Split.edges G ∅ = 0 := by
  have eq := Extraction.sum_degreeTo_self G ∅
  rw [sum_empty] at eq
  unfold Split.edges
  linarith only [eq]

private theorem last_sum (M : C → Fin (2 ^ 0) → SimpleGraph V) (w : SimpleGraph V → ℝ) :
    tally M w = ∑ c, w (M c 0) := by
  apply sum_congr rfl
  intro c _
  exact Fin.sum_univ_one (fun i => w (M c i))

theorem Good.last {F : C → SimpleGraph V} {T : Finset (Finset V)} {d : ℕ} {a b L : ℝ}
    {M : C → Fin (2 ^ 0) → SimpleGraph V} (h : Good F T d a b L 0 M)
    (one : 1 ≤ Split.err d) (big : 3 ≤ Real.sqrt L * eighth d) :
    ∃ J : C → SimpleGraph V, (∀ c, J c ≤ F c ∧ Thin (J c)) ∧
      (∀ S ∈ T, |(∑ c, losses (J c) S) - goalMiss C b S| ≤ 17 * Split.err d) ∧
      ∀ S : Finset V, (S.card : ℝ) ≤ L * d →
        |(∑ c, Split.edges (J c) S) - goalEdges F a S| ≤
          7 * Real.sqrt L * eighth d * S.card := by
  refine ⟨fun c => M c 0, fun c => ⟨h.sub c 0, h.thin c 0⟩, ?_, ?_⟩
  · intro S hs
    have est := h.miss S hs
    rw [pow_zero, Nat.cast_one, one_mul, mul_one, countMiss, last_sum] at est
    exact est.trans (by linarith only [one])
  · intro S hs
    rcases eq_empty_or_nonempty S with empty | nonempty
    · subst S
      simp [goalEdges, no_edges]
    have est := h.edge S hs
    rw [pow_zero, Nat.cast_one, one_mul, mul_one, countEdges, last_sum] at est
    have low : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr nonempty
    have slack := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) S.card)
    exact est.trans (by linarith only [low, slack])

end TotalColoring.Round
