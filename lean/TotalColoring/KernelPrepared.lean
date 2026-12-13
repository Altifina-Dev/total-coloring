import TotalColoring.KernelGeometry

/-! The side-size hypothesis needed by the walk holds for
all paired parts of the extracted family. -/

namespace TotalColoring

open Finset Host
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε s : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}
    (data : Prepared G d μ w L r ε σ α K J A P parts)

theorem Prepared.paired_size (small : 3 * ε ≤ 1 / 100) :
    ∀ i, data.f.family.opposite i ≠ i →
      99/100*(d:ℝ) ≤ (data.f.family.part i).card := by
  rintro ⟨S | W, ⟨p,hp⟩⟩ ne
  · rcases hp with rfl | rfl <;> exact (ne rfl).elim
  change p = data.q W ∨ p = (data.q W).swap at hp
  change 99/100*(d:ℝ) ≤ p.1.card
  have dn := Nat.cast_nonneg (α := ℝ) d
  rcases (data.good W).origin with tight | big
  · obtain ⟨_, _, _, _, _, _, left, right⟩ := tight
    rcases hp with rfl | rfl
    · linarith only [(abs_le.mp left.size).1, mul_le_mul_of_nonneg_right small dn]
    · change 99/100*(d:ℝ) ≤ (data.q W).2.card
      linarith only [(abs_le.mp right.size).1, mul_le_mul_of_nonneg_right small dn]
  obtain ⟨_, Z, _, H, _, f, n, k, C, X, _, _, _, _, fst, snd, j, ℓ, _, _, large⟩ := big
  have extra : 0 ≤ (1 : ℝ) / j * d := by positivity
  rcases hp with rfl | rfl
  · rw [fst,card_map]
    linarith only [large.first, extra, dn]
  · change 99/100*(d:ℝ) ≤ (data.q W).2.card
    rw [snd,card_map]
    linarith only [large.second, extra, dn]

theorem Prepared.pair_sizes (reg : G.IsRegularOfDegree d) (lp : 1 ≤ L) (sp : 0 < s)
    (small : 2 * ε ≤ L/s) (tiny : ∀ j, 3 ≤ j → j ≤ J → α j * (L + 2) ≤ L/s)
    (positive : ∀ j, 3 ≤ j → 0 < α j) (low : 3 * ε ≤ 1/100)
    (cap : L/s ≤ 1/100) (scale : 2 ≤ L/s*d) :
    data.f.family.PairSizes G d (L/s) :=
  ⟨data.paired_size low, data.paired_load reg lp sp small tiny positive, cap, scale⟩

end TotalColoring
