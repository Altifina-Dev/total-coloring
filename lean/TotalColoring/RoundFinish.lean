import TotalColoring.RoundDown
import TotalColoring.RoundInitial
import TotalColoring.RoundLast

/-! Simultaneous rounding for edge-disjoint subgraphs with a common
edge frequency and a common miss frequency, as used in Section 5. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {d p : ℕ} {a b L : ℝ} {F : C → SimpleGraph V} {T : Finset (Finset V)}

theorem Ready.round (r : Ready d p L) (card : Fintype.card C ≤ d)
    (sep : Pairwise fun i j => Disjoint (F i) (F j))
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (singles : ∀ x, {x} ∈ T)
    (bound : ∀ S ∈ T, goalMiss C b S ≤ 1001 * d)
    (lists : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ m ≥ n, ∃ M : C → Fin (2 ^ m) → SimpleGraph V,
      ∀ i, ListBounds (F i) m a b ε (M i)) :
    ∃ J : C → SimpleGraph V, (∀ c, J c ≤ F c ∧ Thin (J c)) ∧
      (∀ S ∈ T, |(∑ c, losses (J c) S) - goalMiss C b S| ≤ 17 * err d) ∧
      ∀ S : Finset V, (S.card : ℝ) ≤ L * d →
        |(∑ c, edges (J c) S) - goalEdges F a S| ≤
          7 * Real.sqrt L * eighth d * S.card := by
  obtain ⟨m, M, good⟩ := initial F T d a b L lists
  induction m with
  | zero => exact good.last r.one r.big
  | succ m ih =>
    obtain ⟨N, next⟩ := good.shorten r card sep small few singles bound
    exact ih N next

end
end TotalColoring.Round
