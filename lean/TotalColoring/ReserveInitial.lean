import TotalColoring.ReserveDouble
import TotalColoring.ReserveGap
import TotalColoring.RestoreDensity
import TotalColoring.RestoreEnvelope

/-! Enter the even regular construction with at most one
nonoriginal neighbor. This controls the density and the two
degree estimates needed at the first stage. -/

namespace TotalColoring.Reserve

open Finset Split Round Restore SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P H : SimpleGraph (Bool × V)} [DecidableRel P.Adj] [DecidableRel H.Adj]
    {T : Finset (Finset V)} {d N t : ℕ} {L β : ℝ} (h : Doubled G P T d t L)

include h

theorem Doubled.extra (i x) : ((P.neighborFinset (i,x)).filter fun z =>
    ¬ (i = z.1 ∧ G.Adj x z.2)).card ≤ 1 := by
  refine (card_le_card ?_).trans (h.one i x)
  rintro ⟨j,y⟩ he
  obtain ⟨hit, miss⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hit, ?_⟩
  change i ≠ j
  rintro rfl
  exact miss ⟨rfl, h.sub i ((P.mem_neighborFinset _ _).mp hit)⟩

theorem Doubled.initial (small : Gap G d N β) : Initial P d N β := by
  exact density G P small (fun i x => by exact_mod_cast h.extra i x)

theorem Doubled.forbidden (reg : G.IsRegularOfDegree d) (z : Bool × V) :
    (clone Bool G ⊔ P).degree z ≤ d+1 := by
  obtain ⟨i,x⟩ := z
  simpa only [reg x] using envelope_degree G G P (fun _ => 1) le_rfl h.extra i x

theorem Doubled.spent (sub : H ≤ P) (z : Bool × V) : excess H (clone Bool G) z ≤ 1 := by
  obtain ⟨i,x⟩ := z
  refine (excess_mono P H _ sub _).trans ?_
  have step := excess_restore G G P (fun _ => 1) h.extra i x
  have zero : excess G G x = 0 := by
    rw [excess, sdiff_eq_empty_iff_subset.mpr (Subset.refl _), card_empty]
  simpa only [zero, zero_add] using step

end TotalColoring.Reserve
