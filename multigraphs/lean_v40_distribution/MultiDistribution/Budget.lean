import MultiDistribution.Locate

/-!
Numerical hypotheses for the odd-set comparison in Lemma 14.4.
The wall parameters bound the error in the normalized edge-cut
of a union of cells. The absolute term is small even for a cut
of order one. The relative term also allows much larger cuts.
-/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical
noncomputable section

variable {V E I C : Type} {G : Graph V E} {P : Layer G I} {Q : Copies P C}

structure Budget (Q : Copies P C) where
  a : ℝ
  l : ℝ
  h : ℝ
  cap : ℝ
  wide : ℝ
  close : ℝ

def moves (P : Layer G I) : ℝ := 6 * (P.μ:ℝ) + 5

def extra (P : Layer G I) : ℝ :=
  P.μ * P.moves / P.k + P.μ * P.moves / P.D

namespace Budget

variable (R : Budget Q)

def change := R.a + Q.ε * (1+R.cap) + (3*Q.ε + 2*R.l)*P.n

def fine := R.a + Q.ε * (1+R.close) + (Q.ε+2*R.l+P.extra)*P.moves

structure Fits : Prop where
  order : P.D ≤ P.n
  copies : 100 ≤ P.n
  dn : 0 ≤ R.a
  ln : 0 ≤ R.l
  links : R.l ≤ 0.04
  eps : Q.ε ≤ 0.004
  relative : Q.ε < 1
  coarse : 1.02 + 12 * (P.μ:ℝ) + R.change < R.wide
  tight : 1.02 + P.moves + R.a + Q.ε ≤ (1-Q.ε)*R.close
  parallel : P.μ * (6 * (P.μ:ℝ)) / P.k ≤ 0.005
  room : (R.h + P.moves) / P.D + R.fine + 2 / (P.n:ℝ) ≤ 1 / (8 * P.μ)

end Budget

variable [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype I]

/-- A union of representatives in one copy and exterior vertices
of that copy. The size test counts all original vertices of the
included cores. -/
structure Region (Q : Copies P C) (J : Finset I) (X : Finset V) : Prop where
  group : J.Nonempty
  few : J.card ≤ 4 * P.μ
  small : X.card + ∑ i ∈ J, P.size i ≤ P.n
  regular : X ⊆ P.M
  outside : Disjoint X Q.pad
  copy : ∀ x ∈ P.reps J ∪ X, ∀ y ∈ P.reps J ∪ X, Q.tag x = Q.tag y

/-- The original comparison data and the three normalized estimates
from the definition of a factor. Only the local tests used in the
odd-set comparison are listed. -/
structure Comparison (Z : Cells Q) (R : Budget Q) : Prop where
  size : ∀ i, (P.D:ℝ) / (2 * P.μ) ≤ P.size i
  high : ∀ J X, Region Q J X → ((Z.high J).card:ℝ) ≤ R.h
  cap : ∀ J X, Region Q J X → cut G Z.A (Z.U J) / P.D ≤ R.cap
  original : ∀ J X, Region Q J X → ∀ x ∈ Z.Y X, links G Z.A x (Z.U J) / P.D ≤ 0.76
  dense : ∀ J X, Region Q J X → (0.001:ℝ) * P.D ≤ (P.μ:ℝ)*X.card →
    R.wide ≤ cut G Z.A (P.reps J ∪ X) / P.D
  odd : ∀ J X, Region Q J X → Odd (P.reps J ∪ X).card →
    1 - P.volume J - (X.card:ℝ)/P.D ≤ cut G Z.A (P.reps J ∪ X) / P.D
  links : ∀ J X, Region Q J X → ∀ x ∈ X ∪ Z.high J,
      |links G Q.H x (Z.U J)/P.k - links G Z.A x (Z.U J)/P.D| ≤ R.l
  induced : ∀ J X, Region Q J X →
    |inner G Q.H (Z.Y X)/P.k - inner G Z.A (Z.Y X)/P.D| ≤ Q.ε * (Z.Y X).card
  wall : ∀ J X, Region Q J X →
    |cut G Q.H (Z.U J)/P.k - cut G Z.A (Z.U J)/P.D| ≤
      R.a + Q.ε * (1 + cut G Z.A (Z.U J)/P.D)

end
end MultiTotal.Distribution.Layer
