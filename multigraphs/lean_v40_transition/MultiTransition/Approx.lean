import MultiFactors.Track

/-! The estimates of Frame.Track can also be maintained between
the selection and the restoration of exact regular degrees. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E]

structure Approx (T : Frame P C) (F : Finset E) (k j : ℕ) (b e : ℝ) : Prop where
  classes : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i,
    |(P.cl F x i:ℝ)/k - (P.cl T.A x i:ℝ)/T.D| ≤ e
  bags : ∀ x ∈ P.W, |((P.bag F x).card:ℝ)/k - ((P.bag T.A x).card:ℝ)/T.D| ≤ e
  degree : ∀ x, |((G.star F x).card:ℝ)/k - ((G.star T.A x).card:ℝ)/T.D| ≤ e
  reps : ∀ x, x ∈ P.X ∨ x ∈ P.W →
    |(P.count F (.reps x):ℝ)/k - (P.count T.A (.reps x):ℝ)/T.D| ≤ e
  group : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i,
    |(P.count F (.group x i):ℝ)/k - (P.count T.A (.group x i):ℝ)/T.D| ≤ e
  into : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i,
    |(P.count F (.into x i):ℝ)/k - (P.count T.A (.into x i):ℝ)/T.D| ≤ e
  signs : ∀ i, (part P i false).Nonempty →
    |P.signed F i/k - P.signed T.A i/T.D| ≤ b + e
  cuts : ∀ I : Finset J, I.card ≤ j →
    |P.wall F I/k - P.wall T.A I/T.D| ≤ I.card*b + e*(1 + P.wall T.A I/T.D)
  induced : ∀ S ⊆ P.X, S.card ≤ T.n →
    |TotalColoring.Split.mass F (Factor.inSet G S)/k - TotalColoring.Split.mass T.A (Factor.inSet G S)/T.D| ≤ e * S.card

end
end MultiTotal.Transition
