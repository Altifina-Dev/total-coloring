import MultiTotalNext.RoundStageErase
import TotalColoring.RestoreScale

/-! A common large-degree bound on the deficit totals in every
padding side. The v66 rate at a quarter of the present parameter
pays the full main term and twice the required error coefficient. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

/-- The incoming test rate, written out to keep the numerical estimate
independent of how the simultaneous tests are chosen. -/
abbrev candidateRate (d N r : ℕ) (γ : ℝ) :=
  12 * (r:ℝ) / (N * γ * d) + 102 * err d / (γ * d)

structure CandidateScale (d N j : ℕ) (γ : ℝ) : Prop where
  nonneg : 0 ≤ candidateRate d N (2^j) γ
  one : candidateRate d N (2^j) γ ≤ 1
  small : candidateRate d N (2^j) γ ≤ err d
  total : 1001 * ((N*d:ℕ):ℝ) * candidateRate d N (2^j) γ + err d ≤ d

variable {N d j : ℕ} {γ : ℝ}

private theorem rate_comparison (dp : 0 < d) (np : 0 < N) (gp : 0 < γ) (r : ℕ) :
    candidateRate d N r γ ≤ TotalColoring.Restore.rate d (N*d) r (γ/4) := by
  calc
    _ ≤ 12 * (r:ℝ) / (N * γ * d) + 204 * err d / (γ * d) := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by unfold err; positivity)) (by positivity))
    _ = _ := by
      unfold TotalColoring.Restore.rate
      rw [Nat.cast_mul]
      field_simp
      ring

theorem candidate_scale (N : ℕ) (np : 0 < N) {γ : ℝ} (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ j, Width d j → CandidateScale d N j γ := by
  obtain ⟨D,go⟩ := TotalColoring.Restore.scale (N:ℝ) (γ/4)
    (Nat.cast_pos.mpr np) (by positivity)
  refine ⟨D, ?_⟩
  intro d hd j w
  have nd : d ≤ N*d := by
    simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ N from np)
  obtain ⟨unit,small,total,_⟩ := go d hd (N*d) (2^j) nd (Nat.cast_mul _ _).le w.small w.logs
  have cmp := rate_comparison w.dp np gp (2^j)
  have nn : 0 ≤ candidateRate d N (2^j) γ := by unfold candidateRate err; positivity
  have budget := (add_le_add
    (mul_le_mul_of_nonneg_left cmp (show 0 ≤ 1001 * ((N*d:ℕ):ℝ) by positivity))
    (le_refl (err d))).trans total
  refine ⟨nn, ?_, cmp.trans small, budget⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr w.dp : (0:ℝ) < d)
  rw [mul_one]
  have high : (d:ℝ) ≤ 1001 * ((N*d:ℕ):ℝ) := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr nd, Nat.cast_nonneg (α := ℝ) d]
  exact (mul_le_mul_of_nonneg_right high nn).trans
    ((le_add_of_nonneg_right (zero_le_one.trans unit)).trans budget)

theorem CandidateScale.side {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {Q : V → Finset E} (s : CandidateScale d N j γ)
    (Y : Finset V) (size : Y.card ≤ 1001 * (N*d))
    (bound : ((∑ x ∈ Y, (incoming G Q x).card) : ℝ) ≤
      candidateRate d N (2^j) γ * Y.card + err d) :
    (∑ x ∈ Y, (incoming G Q x \ Q x).card) ≤ d := by
  have size' : (Y.card:ℝ) ≤ 1001 * ((N*d:ℕ):ℝ) := by exact_mod_cast size
  refine le_trans (sum_le_sum (s := Y) (fun x _ => card_le_card
    (show incoming G Q x \ Q x ⊆ incoming G Q x from sdiff_subset))) ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  rw [mul_comm _ (Y.card:ℝ)] at bound
  exact bound.trans ((add_le_add (mul_le_mul_of_nonneg_right size' s.nonneg) le_rfl).trans s.total)

end
end MultiTotal.Stage
