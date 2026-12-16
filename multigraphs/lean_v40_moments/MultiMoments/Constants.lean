import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MultiTotal.Moments

/-! Constants of Lemma 2.10. Only positive orders enter the statement. -/

namespace MultiTotal.Moments

noncomputable section

def lambdaK (n : ℕ) (m d : ℝ) (k : ℕ) : ℝ :=
  let j := k * (2 * n + 3)
  ((n : ℝ) + 1) ^ (2 * k) * (j : ℝ) ^ j * ((k : ℝ) + 1) ^ j *
    4 ^ k * m ^ k * d ^ (2 * k * n)

def phi (n : ℕ) (m d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => lambdaK n m d 1 / 2
  | k + 2 => max (2 * phi n m d (k + 1) ^ (((k : ℝ) + 2) / ((k : ℝ) + 1)))
      ((2 * ((k : ℝ) + 2) ^ 2) ^ (k + 2) * lambdaK n m d (k + 2))

end
end MultiTotal.Moments
