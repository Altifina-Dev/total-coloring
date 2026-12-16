import MultiMain.MissBounds
import MultiTotalNext.RoundStageAllowance

/-!
## Exceptional sets in the first copy

The main term and the first part of the incoming charge cost at most
13/8 per vertex. The degree reserve leaves the remaining part below
3/8 per vertex. Together with six units for the initial restoration and
one for the last loss this gives the coefficient nine.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Split TotalColoring.Round
open scoped Classical
noncomputable section

variable {d n N r : ℕ} {θ γ : ℝ}

structure ExceptionalScale (d : ℕ) (γ : ℝ) : Prop where
  pos : 0 < d
  rate : ∀ {n : ℕ}, n ≤ 2 * ticks d + 1 → 8 * (102 * (n : ℝ) * err d) ≤ 3 * (γ * d)
  slack : ∀ {n : ℕ}, n ≤ 2 * ticks d + 1 → (n : ℝ) * (18 * err d) + err d ≤ allowance d

theorem ExceptionalScale.of_room (h : Room d θ γ) (dp : 0 < d) (tp : 0 < θ) (gp : 0 < γ) :
    ExceptionalScale d γ := by
  let k := 2 * ticks d + 1
  have en : 0 ≤ err d := by unfold err; positivity
  have extra : 0 ≤ 200 * Real.log d ^ 2 / (θ * γ) := by positivity
  have cap : 1 + 200 * Real.log d ^ 2 / (θ * γ) + (k : ℝ) * (23 * err d) ≤ allowance d :=
    h.changes
  have part (m : ℕ) (le : m ≤ k) : (m : ℝ) * err d ≤ (k : ℝ) * err d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) en
  have full : err d ≤ (k : ℝ) * err d :=
    le_mul_of_one_le_left en (by exact_mod_cast (show 1 ≤ k by unfold k; omega))
  refine ⟨dp, ?_, ?_⟩
  · intro m le
    linarith only [cap, h.spare, part m le, full, en, extra]
  · intro m le
    linarith only [cap, part m le, full, en, extra]

theorem exceptional_scale (γ : ℝ) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ExceptionalScale d γ := by
  obtain ⟨D, large⟩ := room 1 γ zero_lt_one gp
  refine ⟨max D 1, fun d hd => ?_⟩
  obtain ⟨le, dp⟩ := max_le_iff.mp hd
  exact ExceptionalScale.of_room (large d le) dp zero_lt_one gp

theorem ExceptionalScale.cost (scale : ExceptionalScale d γ) (gp : 0 < γ) (gu : γ ≤ 1)
    (ng : 8 ≤ (N : ℝ) * γ) (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1) :
    (r : ℝ) / ((N*d:ℕ):ℝ) + incomingCost d N r n γ ≤ 2 := by
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr scale.pos
  have large := ng.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) gu)
  have np : 0 < (N : ℝ) := by linarith only [large]
  have low : (r : ℝ) ≤ d := Nat.cast_le.mpr rd
  have main : (r : ℝ) / ((N*d:ℕ):ℝ) ≤ 1/8 := by
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [low, mul_le_mul_of_nonneg_right large dp.le]
  have base : 12 * (r : ℝ) / (N * γ * d) ≤ 12/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [low, mul_le_mul_of_nonneg_right ng dp.le]
  have rest : 102 * (n : ℝ) * err d / (γ * d) ≤ 3/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [scale.rate steps]
  unfold incomingCost
  linarith only [main, base, rest]

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {M : Fin r → SimpleGraph V} {b w q : V → ℕ}

theorem FirstOutput.exceptional (o : FirstOutput G F T L Z a M b w d N n γ)
    (scale : ExceptionalScale d γ) (gp : 0 < γ) (gu : γ ≤ 1) (ng : 8 ≤ (N : ℝ) * γ)
    (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1) (hq : ∀ x, w x ≤ q x)
    (l : V → ℕ) (one : ∀ x, l x ≤ 1) (S : Finset V) (hs : S ∈ T)
    (cap : (∑ x ∈ S, (q x : ℝ)) ≤ 6 * S.card + err d) :
    (∑ x ∈ S, ((requests M x + l x : ℕ) : ℝ)) ≤ 9 * (S.card : ℝ) + allowance d := by
  have loss : (∑ x ∈ S, (l x : ℝ)) ≤ S.card := by
    calc
      _ ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum fun x _ => by exact_mod_cast one x
      _ = _ := by simp
  have raw := o.miss_sum_loss hq S hs l
  rw [mul_div_right_comm] at raw
  have cost := mul_le_mul_of_nonneg_right (scale.cost gp gu ng rd steps)
    (Nat.cast_nonneg (α := ℝ) S.card)
  linarith only [raw, cap, loss, cost, scale.slack steps]

end
end MultiTotal.Stage
