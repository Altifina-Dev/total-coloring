import MultiProjection.Data
import MultiSwitch.Stock

/-! Matchings in the original copy. Each color has original
edge names, private auxiliary pairs, and fresh virtual pairs. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)}

def added (F : Fin t → Finset (V × V)) (x : V) :=
  ∑ c, ((pairStar (F c) x).card:ℝ)

def misses (G : Graph V E) (M : Fin t → Finset E) (D F : Fin t → Finset (V × V))
    (Y : Finset V) :=
  ∑ c, ∑ x ∈ Y, (1 - ((G.star (M c) x).card:ℝ) - (pairStar (D c) x).card -
    (pairStar (F c) x).card)

structure Family [Fintype E] (T : Frame P C) (L Z : I → Finset V) (A : Finset E)
    (M : Fin t → Finset E) (D F : Fin t → Finset (V × V)) : Prop where
  subset : ∀ c, M c ⊆ A
  disjoint : Pairwise fun i j => Disjoint (M i) (M j)
  degree : ∀ c x, (G.star (M c) x).card + (pairStar (D c) x).card +
    (pairStar (F c) x).card ≤ 1
  pairs : ∀ c x y, (x,y) ∈ D c → ValidPair T x y
  fresh : ∀ c x y, (x,y) ∈ F c → ¬(G.view univ).Adj x y ∧ Switch.pair L Z x y
  separate : ∀ c d x y, (x,y) ∈ F c → (x,y) ∈ F d ∨ (y,x) ∈ F d → c = d

structure Tests (T : Frame P C) (L Z : I → Finset V) (w : I → ℝ)
    (H : Finset (Finset V)) (N s t : ℕ) (b η δ : ℝ) (u : Finset V → ℝ) : Prop where
  regular : ∀ Y ∈ H, |u Y - t*((Y.card:ℝ)/T.n)| ≤
    regularCost T.D N T.μ t s Y.card δ
  side : ∀ i, |(u (L i) - t*(((L i).card:ℝ)/T.n)) -
      (u (Z i) - t*(((Z i).card:ℝ)/T.n))| ≤ sideCost T.D t s δ (w i)
  total : ∀ i, |u (part P i true) + u (part P i false) -
      t*(1.25*(T.size i:ℝ)/T.D)| ≤ s*(34*err T.D)
  gap : ∀ i, (part P i false).Nonempty →
    |u (part P i true) - u (part P i false)| ≤
      t*(b+T.ε+2*η) + s*(34*err T.D)


structure Trace [Fintype E] (T : Frame P C) (L Z : I → Finset V) (w : I → ℝ)
    (H : Finset (Finset V)) (A : Finset E) (W : Finset V) (N s : ℕ) (b η δ : ℝ)
    (M : Fin t → Finset E) (D F : Fin t → Finset (V × V)) (u : Finset V → ℝ) : Prop where
  family : Family T L Z A M D F
  slots : ∀ x, added F x ≤ s*(22*err T.D+2)
  tests : Tests T L Z w H N s t b η δ u
  change : ∀ Y, 0 ≤ misses G M D F Y - u Y ∧ misses G M D F Y - u Y ≤ (W ∩ Y).card

end
end MultiTotal.Restriction
