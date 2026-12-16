import MultiMain.MissBounds
import MultiTotalNext.RoundStageAllowance

/-!
## Pointwise estimates at the end of the first copy

The same stage budget that bounds the changes in the forbidden graph
pays for all misses at a singleton. Its factor 23 leaves five units
per stage after the rounding errors. The degree reserve bounds the
part of the incoming charge proportional to the cumulative error.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Split TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {d n N r : ℕ} {θ γ : ℝ}

structure MissScale (d : ℕ) (θ γ : ℝ) : Prop where
  pos : 0 < d
  many : 12 ≤ γ * Stage.ticks d
  small : ∀ {n : ℕ}, n ≤ 2 * Stage.ticks d + 1 → 102 * (n : ℝ) * err d ≤ γ * d
  degree : ∀ {n : ℕ}, n ≤ 2 * Stage.ticks d + 1 → (n : ℝ) * (3 * err d) ≤ allowance d
  request : ∀ {n : ℕ}, n ≤ 2 * Stage.ticks d + 1 →
    1 + (n : ℝ) * (18 * err d) + (Stage.ticks d + 1 : ℝ) +
      200 * ((Real.log d)^2 / (θ * γ)) + 1 ≤ allowance d

theorem MissScale.of_room (h : Room d θ γ) (dp : 0 < d) (tp : 0 < θ) (gp : 0 < γ) :
    MissScale d θ γ := by
  let k := 2 * ticks d + 1
  have en : 1 ≤ err d := by simpa [err] using err_mono dp
  have tn : 0 ≤ (ticks d : ℝ) := Nat.cast_nonneg _
  have full : 2 * (ticks d : ℝ) + 1 ≤ (k : ℝ) * err d := by
    simpa [k] using mul_le_mul_of_nonneg_left en (Nat.cast_nonneg (α := ℝ) k)
  have part (m : ℕ) (le : m ≤ k) : (m : ℝ) * err d ≤ (k : ℝ) * err d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (zero_le_one.trans en)
  have extra : 0 ≤ 200 * ((Real.log d)^2 / (θ * γ)) := by positivity
  have cap := h.changes
  change changes d k θ γ ≤ allowance d at cap
  rw [changes, mul_div_assoc] at cap
  refine ⟨dp, h.ticks, ?_, ?_, ?_⟩
  · intro m le
    linarith only [cap, h.spare, part m le, full, tn, extra]
  · intro m le
    linarith only [cap, part m le, full, tn, extra]
  · intro m le
    linarith only [cap, part m le, full, tn]

theorem miss_scale (θ γ : ℝ) (tp : 0 < θ) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, MissScale d θ γ := by
  obtain ⟨D, large⟩ := room θ γ tp gp
  refine ⟨max D 1, fun d hd => ?_⟩
  obtain ⟨le, dp⟩ := max_le_iff.mp hd
  exact MissScale.of_room (large d le) dp tp gp

theorem MissScale.point (scale : MissScale d θ γ) (gp : 0 < γ) (np : 2 ≤ N)
    (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1) :
    (r : ℝ) / ((N*d:ℕ):ℝ) + n * (18 * err d) + incomingCost d N r n γ +
      200 * ((Real.log d)^2 / (θ * γ)) + 1 ≤ allowance d := by
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr scale.pos
  have one : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have positive := zero_lt_one.trans_le one
  have cmp := (Nat.cast_le (α := ℝ) |>.mpr rd).trans (le_mul_of_one_le_left dp.le one)
  have main : (r : ℝ) / ((N*d:ℕ):ℝ) ≤ 1 := by
    rw [Nat.cast_mul]
    exact (div_le_one (by positivity)).mpr cmp
  have base : 12 * (r : ℝ) / (N * γ * d) ≤ ticks d := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right scale.many (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_left cmp (show 0 ≤ γ * ticks d by positivity)]
  have rest : 102 * (n : ℝ) * err d / (γ * d) ≤ 1 :=
    (div_le_one (by positivity)).mpr (scale.small steps)
  unfold incomingCost
  exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add main le_rfl)
    (add_le_add base rest)) le_rfl) le_rfl) (scale.request steps)

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {U : Fin r → SimpleGraph V} {b w q : V → ℕ}

theorem FirstOutput.pointwise (o : FirstOutput G F T L Z a U b w d N n γ)
    (scale : MissScale d θ γ) (gp : 0 < γ) (np : 2 ≤ N) (rd : r ≤ d)
    (steps : n ≤ 2 * ticks d + 1) (singles : ∀ x, {x} ∈ T)
    (hq : ∀ x, w x ≤ q x) (qcap : ∀ x, (q x : ℝ) ≤ 200 * ((Real.log d)^2 / (θ * γ)))
    (l : V → ℕ) (one : ∀ x, l x ≤ 1) (x : V) :
    ((requests U x + l x : ℕ) : ℝ) ≤ allowance d ∧
      (added (G.view univ) U x : ℝ) ≤ allowance d := by
  refine ⟨(o.miss_singleton_loss hq x (singles x) l (one x)).trans ?_,
    (o.load x).trans (scale.degree steps)⟩
  exact (add_le_add (add_le_add le_rfl (qcap x)) le_rfl).trans (scale.point gp np rd steps)

end
end MultiTotal.Stage
