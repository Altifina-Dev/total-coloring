import TotalColoring.BalanceNumbers
import TotalColoring.BalanceTests
import TotalColoring.SpreadBounds

/-! The balanced early classes live on the stripped host. Test
vertices in the ordinary blocks include the auxiliary vertices. -/

namespace TotalColoring.Host.Parts

open Finset Round Kempe
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L γ s : ℝ} {d r : ℕ} (R : P.Rows G L d)

abbrev unionGraph (J : Fin r → SimpleGraph (P.Vertex G L d)) :=
  selected (fun c => P.strip G L d (J c))

structure Early {F : SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes F (Fin r))
    (w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ) (γ s : ℝ) : Prop where
  cover : B.covers
  spread : Spread.Bounds B (P.liveZone G L d) w (P.watch G R) d
  ordinary : ∀ i, P.opposite i = i → ∀ c, P.boundaryCount G (B.colorGraph c) i ≤
    (P.load G i : ℝ) / d + 3 * 85^4 * (d : ℝ)^((1:ℝ)/3)
  paired : ∀ i, P.opposite i ≠ i → ∀ c, B.count c (P.originalPart G L d i) ≤
    2 + (P.load G i : ℝ) / r
  exact_count : ∀ i, P.opposite i ≠ i → ∀ c,
    B.count c (P.originalPart G L d i) = P.boundaryCount G (B.colorGraph c) i
  discrepancy : ∀ i, P.opposite i ≠ i →
    let φ := B.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
    (∀ c, |φ c| ≤ 2) ∧ (∑ c, |φ c|) ≤ r ∧
      |∑ c, φ c| ≤ 32*d/(γ*s) + 2*(d : ℝ)^((9:ℝ)/10)

variable {P G R} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (a : P.Classes G R Q T J γ s)
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r))

include a

theorem Classes.early (reg : G.IsRegularOfDegree d) (ready : Ready L d)
    (bounds : P.Bounds G d L) (gp : 0 < γ) (gl : γ ≤ 1) (rd : r ≤ d) (pr : 0 < r)
    (small : 32*d/(γ*s) + 2*(d : ℝ)^((9:ℝ)/10) < r)
    (full : B.covers)
    (good : Smooth B (P.fineParts G L d) (P.pairedCores G L d) (P.pairedFlip G L d))
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (spread : Spread.Bounds B (P.liveZone G L d) w (P.watch G R) d) :
    P.Early G R B w γ s := by
  refine ⟨full, spread, ?_, a.paired_row B full pr good,
    fun i hi c => a.paired_count B c i hi, ?_⟩
  · intro i fixed c
    exact a.ordinary_row B reg ready bounds c i fixed
      (spread.size c _ (P.watch_short G R i fixed))
  · intro i paired
    obtain ⟨one,total⟩ := a.paired_balanced B full reg ready bounds gp gl rd small good i paired
    refine ⟨one,total,?_⟩
    rw [a.paired_total B full i paired]
    exact (a.totals reg ready bounds gp gl rd).2 i paired

theorem Classes.free_count (full : B.covers) (x) (hx : x ∈ P.liveZone G L d) :
    Spread.misses B x = requests J x :=
  (Spread.misses_cover a.physical_covers full x).trans (a.physical_requests x hx)

end
end TotalColoring.Host.Parts
