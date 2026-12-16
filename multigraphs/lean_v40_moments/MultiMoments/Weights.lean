import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import MultiTotal.Moments

/-! A marginal with two possible values in each of two parts. -/

namespace MultiTotal.Moments

open MeasureTheory
noncomputable section

abbrev Four := Bool × Bool

def weighted {A : Type} [MeasurableSpace A] (a : Four → A) (p : Four → ℝ) : Measure A :=
  ∑ b, ENNReal.ofReal (p b) • Measure.dirac (a b)

def Atomic {A : Type} [MeasurableSpace A] (μ : Measure A) : Prop :=
  ∃ (a : Four → A) (p : Four → ℝ), (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = 1 ∧ μ = weighted a p

end
end MultiTotal.Moments
