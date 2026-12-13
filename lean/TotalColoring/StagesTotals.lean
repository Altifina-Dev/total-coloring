import TotalColoring.StagesOnHost
import TotalColoring.StagesBoundary

/-! The boundary totals are estimates on the actual original
incidences. A short-side vertex is supported by its own long side
even if the part was ineligible for helper exchanges. -/

namespace TotalColoring.Host.Parts

open Finset Round Restore
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L γ s : ℝ} {d r : ℕ} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (out : P.Classes G R Q T J γ s)

include out

theorem Classes.edges (c x y) (e : (J c).Adj x y) :
    (P.host G R).Adj x y ∨
      ∃ i, across (P.longSet G L d i) (P.shortSet G L d i) (x,y) := by
  rcases out.allowed c x y e with old | ⟨_, k, hit⟩
  · exact .inl old
  · exact .inr ⟨k.val, hit⟩

theorem Classes.pure (i c) (z) (hz : z ∈ P.shortSet G L d i) :
    (J c).neighborFinset z ⊆ P.longSet G L d i := by
  intro y hy
  rcases out.edges c z y (((J c).mem_neighborFinset z y).mp hy) with e | ⟨k, hit⟩
  · exact P.host_pure G R i z hz (((P.host G R).mem_neighborFinset z y).mpr e)
  rcases hit with long | short
  · exact (Finset.disjoint_left.mp ((P.apart G L d).sep k i) long.1 hz).elim
  · have eq : k = i := by_contra fun ne =>
      Finset.disjoint_left.mp ((P.apart G L d).right ne) short.1 hz
    subst k
    exact short.2

theorem Classes.totals (reg : G.IsRegularOfDegree d) (ready : Ready L d)
    (h : P.Bounds G d L) (gp : 0 < γ) (gl : γ ≤ 1) (rd : r ≤ d) :
    (∀ i, |(∑ c, P.boundaryCount G (J c) i) - r * ((P.load G i : ℝ) / d)| ≤
      14020 * d / γ) ∧
    ∀ i, P.opposite i ≠ i →
      |∑ c, (P.boundaryCount G (J c) i - P.boundaryCount G (J c) (P.opposite i) -
        ((P.part i).card : ℝ) + (P.part (P.opposite i)).card)| ≤
        32*d/(γ*s) + 2*(d : ℝ)^((9:ℝ)/10) :=
  P.boundary_estimates G R reg ready h gp gl s rd J out.thin out.sep out.edges out.pure
    out.long out.short out.difference

end
end TotalColoring.Host.Parts
