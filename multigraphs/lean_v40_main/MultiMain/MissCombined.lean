import MultiMain.MissScale
import MultiMain.MissExceptional

/-!
## When the initial charge includes the last loss

Each vertex can have one further miss already counted in w. Apply the
tested bounds with the enlarged charge q + 1. Its cost on a test is
exactly the cardinality of that test in addition to the charge for q.
-/

namespace MultiTotal.Stage.FirstOutput

open Finset TotalColoring.Split TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {d n N r : ℕ} {θ γ : ℝ} {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {U : Fin r → SimpleGraph V} {b w q : V → ℕ}

theorem pointwise_combined (o : FirstOutput G F T L Z a U b w d N n γ)
    (scale : MissScale d θ γ) (gp : 0 < γ) (np : 2 ≤ N) (rd : r ≤ d)
    (steps : n ≤ 2 * ticks d + 1) (singles : ∀ x, {x} ∈ T)
    (hq : ∀ x, w x ≤ q x + 1) (qcap : ∀ x, (q x : ℝ) ≤ 200 * ((Real.log d)^2 / (θ * γ)))
    (x : V) :
    (requests U x : ℝ) ≤ allowance d ∧ (added (G.view univ) U x : ℝ) ≤ allowance d := by
  refine ⟨?_, (o.load x).trans (scale.degree steps)⟩
  have raw := o.miss_singleton (q := fun y => q y + 1) hq x (singles x)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at raw
  exact raw.trans ((add_le_add (add_le_add le_rfl (qcap x)) le_rfl).trans
    (scale.point gp np rd steps))

theorem exceptional_combined (o : FirstOutput G F T L Z a U b w d N n γ)
    (scale : ExceptionalScale d γ) (gp : 0 < γ) (gu : γ ≤ 1) (ng : 8 ≤ (N : ℝ) * γ)
    (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1) (hq : ∀ x, w x ≤ q x + 1)
    (S : Finset V) (hs : S ∈ T) (cap : (∑ x ∈ S, (q x : ℝ)) ≤ 6 * S.card + err d) :
    (∑ x ∈ S, (requests U x : ℝ)) ≤ 9 * (S.card : ℝ) + allowance d := by
  have raw := o.miss_sum (q := fun y => q y + 1) hq S hs
  rw [mul_div_right_comm] at raw
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at raw
  have cost := mul_le_mul_of_nonneg_right (scale.cost gp gu ng rd steps)
    (Nat.cast_nonneg (α := ℝ) S.card)
  linarith only [raw, cap, cost, scale.slack steps]

end
end MultiTotal.Stage.FirstOutput
