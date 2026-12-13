import TotalColoring.RoundReindex
import TotalColoring.RoundGeometric

/-! Work with totals over the current lists. A unit allowance per
entry accounts for the initial approximation. The remaining terms
absorb the errors of all preceding halvings. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype C]

def countMiss {m : ℕ} (M : C → Fin (2 ^ m) → SimpleGraph V) (S : Finset V) :=
  tally M (fun H => losses H S)

def countEdges {m : ℕ} (M : C → Fin (2 ^ m) → SimpleGraph V) (S : Finset V) :=
  tally M (fun H => edges H S)

def goalMiss (C : Type) [Fintype C] (b : ℝ) (S : Finset V) :=
  (Fintype.card C : ℝ) * (b * S.card)

def goalEdges (F : C → SimpleGraph V) (a : ℝ) (S : Finset V) :=
  ∑ c, a * edges (F c) S

structure Good (F : C → SimpleGraph V) (T : Finset (Finset V)) (d : ℕ) (a b L : ℝ)
    (m : ℕ) (M : C → Fin (2 ^ m) → SimpleGraph V) : Prop where
  sub : ∀ c i, M c i ≤ F c
  thin : ∀ c i, Thin (M c i)
  miss : ∀ S ∈ T, |countMiss M S - ((2 ^ m : ℕ) : ℝ) * goalMiss C b S| ≤
    ((2 ^ m : ℕ) : ℝ) + 16 * err (d * 2 ^ m)
  edge : ∀ S : Finset V, (S.card : ℝ) ≤ L * d →
    |countEdges M S - ((2 ^ m : ℕ) : ℝ) * goalEdges F a S| ≤
    ((2 ^ m : ℕ) : ℝ) + (20 / 3) * Real.sqrt L * eighth (d * 2 ^ m) * S.card

end
end TotalColoring.Round
