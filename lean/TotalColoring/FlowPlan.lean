import TotalColoring.RouteMenu

/-! Fix the decidable instances of the menu before specializing its
vertex type to the host. -/

namespace TotalColoring.Oriented.System

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

abbrev Plan (a : ℕ) := (D.menu h).Parameters a

end TotalColoring.Oriented.System
