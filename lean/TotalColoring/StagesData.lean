import TotalColoring.Restore
import TotalColoring.RestoreLayoutCopies
import TotalColoring.RestoreRestrict
import TotalColoring.RestoreEnvelope

/-! A sequence of stages viewed on its first vertex set. The value
a x counts the misses at x caused by discarding edges between
copies. The other misses have a two-sided estimate. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] {r d : ℕ}

def added (G : SimpleGraph V) [DecidableRel G.Adj] (J : Fin r → SimpleGraph V) (x : V) :=
  excess (selected J) G x

def grant (d N r n : ℕ) (γ : ℝ) :=
  ((r : ℝ) * (d / (N : ℝ)) + n * (17 * err d)) / (γ * d / 3)

structure Output (G F : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset (Finset V)) (Y Z U : K → Finset V) (X : V → Finset V)
    (J : Fin r → SimpleGraph V) (a : V → ℕ) (d N n : ℕ) (γ : ℝ) : Prop where
  thin : ∀ i, Thin (J i)
  sep : Pairwise fun i j => Disjoint (J i) (J j)
  allowed : ∀ i x y, (J i).Adj x y → G.Adj x y ∨
    (¬ F.Adj x y ∧ ∃ k, across (Y k) (Z k) (x,y))
  load : ∀ x, (added G J x : ℝ) ≤ n * (5 * err d)
  paid : ∀ x, a x ≤ requests J x
  near : ∀ S ∈ A, |(∑ x ∈ S, ((requests J x : ℝ) - a x)) -
    r * (S.card / (N : ℝ))| ≤ n * (17 * err d)
  test : ∀ S ∈ A, (∑ x ∈ S, (a x : ℝ)) ≤ S.card * grant d N r n γ + n * err d
  block : ∀ k, (∑ x ∈ Y k ∪ Z k, (a x : ℝ)) ≤
    r * slope (Y k) (Z k) (U k) X N (γ*d/3) + n * toll (U k) d (γ*d/3)

end
end TotalColoring.Stages
