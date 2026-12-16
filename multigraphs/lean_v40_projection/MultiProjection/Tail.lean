import MultiProjection.Data

/-! Estimates for a projected tail, with the costs of restoring
one full batch displayed separately. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers TotalColoring.Split Iteration
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D : Fin t → Finset (V × V)}

structure Tail (T : Frame P C) (L Z : I → Finset V) (w : I → ℝ)
    (H : Finset (Finset V)) (A S : Finset E) (N s q : ℕ) (b η δ : ℝ)
    (M : Fin t → Finset E) (D : Fin t → Finset (V × V)) : Prop where
  pack : Pack T A S M D
  slots : ∀ x, used G M S x ≤ ((s+1:ℕ):ℝ)*(22*err T.D+2)
  regular : ∀ Y ∈ H, |missing G M D Y - t*((Y.card:ℝ)/T.n)| ≤
    regularCost T.D N T.μ t s Y.card δ + (Restore.rate T.D N q T.μ δ*Y.card + err T.D)
  side : ∀ i, |(missing G M D (L i) - t*(((L i).card:ℝ)/T.n)) -
      (missing G M D (Z i) - t*(((Z i).card:ℝ)/T.n))| ≤ sideCost T.D t s δ (w i) + Switch.unmatched T.D q δ (w i)
  total : ∀ i, |missing G M D (part P i true) + missing G M D (part P i false) -
      t*(1.25*(T.size i:ℝ)/T.D)| ≤ s*(34*err T.D)
  gap : ∀ i, (part P i false).Nonempty →
    |missing G M D (part P i true) - missing G M D (part P i false)| ≤
      t*(b+T.ε+2*η) + s*(34*err T.D)


end
end MultiTotal.Projection
