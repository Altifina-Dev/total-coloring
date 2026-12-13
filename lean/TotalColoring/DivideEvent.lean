import TotalColoring.DivideBlock
import TotalColoring.DivideSumBlocks

/-! A bad event for each test and scale. The fresh signs outside
the corresponding block cannot affect its centered sum. -/

namespace TotalColoring.Divide

open Finset Selection
open scoped Classical
noncomputable section

variable {X B : Type} [Fintype X] [DecidableEq B]
    (v : X → B) (label : X → Bool ≃ Bool) (w : X → ℝ)

def tolerance (s : ℝ) (j : ℕ) :=
  ((block w j).card : ℝ) / s + s ^ 3 * (j + 1)

def bad (s : ℝ) (j : ℕ) (f : B → Bool) :=
  (1 / 2 : ℝ) ^ j * tolerance w s j < |delta v label w (block w j) f|

theorem depends (s : ℝ) (j : ℕ) :
    Depends ((block w j).image v) (bad v label w s j) := by
  intro f g agree
  have eq : delta v label w (block w j) f = delta v label w (block w j) g := by
    unfold delta
    congr 1
    exact sum_congr rfl fun x hx => by rw [agree _ (mem_image_of_mem v hx)]
  simp only [bad, eq]

omit [DecidableEq B] in
theorem empty_ok {s : ℝ} (hs : 85 ≤ s) (j : ℕ) (f : B → Bool) (out : block w j = ∅) :
    ¬bad v label w s j f := by
  have sp : 0 < s := by linarith
  simp only [bad, tolerance, out, card_empty, Nat.cast_zero, zero_div, zero_add,
    delta, sum_empty, sub_zero, abs_zero, not_lt]
  positivity

theorem bad_eq (s : ℝ) (j : ℕ) (f : B → Bool) :
    bad v label w s j f ↔
      tolerance w s j < |∑ b ∈ (block w j).image v,
        if f b then coeff v label w (block w j) ((1 / 2) ^ j) b
        else -coeff v label w (block w j) ((1 / 2) ^ j) b| := by
  have pos : 0 < (1 / 2 : ℝ) ^ j := by positivity
  rw [← grouped, abs_div, abs_of_pos pos, lt_div_iff₀ pos, mul_comm, bad]

end
end TotalColoring.Divide
