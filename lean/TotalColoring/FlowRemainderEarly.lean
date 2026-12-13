import TotalColoring.FlowRemainderCount

/-! Use the incidence estimate with the set of discarded vertices.
The selected matchings cover all but the original requests and the
neighbors lost when the auxiliary edges were removed. -/

namespace TotalColoring.Host.Parts

open Finset Round Restore
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

variable {P G R Q} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {Tests : Finset (Finset (P.Vertex G L d))}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    (h : P.WalkInput G R Q N j γ η)
    (classes : P.Classes G R Q Tests J γ s)

include classes

theorem Classes.selected_requests (x : P.Vertex G L d) :
    ((selected J).degree x : ℝ) + requests J x = r := by
  rw [degree_union (selected J) J (fun _ _ => Iff.rfl) classes.sep, Nat.cast_sum]
  have eq := matched_degree J classes.thin x
  rwa [← requests_eq, sum_singleton, Fintype.card_fin] at eq

theorem Classes.stripped_free (cover : B.covers) (x : P.Vertex G L d)
    (hx : ¬P.aux G L d x) :
    (Spread.misses B x : ℝ) = requests J x +
      (((selected J).neighborFinset x ∩ P.dormant G L d).card : ℝ) := by
  have count : (P.unionGraph G J).degree x + Spread.misses B x = r := by
    have eq := B.free_card_of_cover cover x
    rw [Fintype.card_fin] at eq
    exact eq
  have total : ((P.unionGraph G J).degree x : ℝ) + Spread.misses B x = r := by
    exact_mod_cast count
  have strip := P.strip_row G (selected J) x hx
  rw [P.selected_degree G J x] at strip
  linarith only [classes.selected_requests x, total, strip]

include h

theorem WalkInput.initial_degree {β : ℝ} (real : P.Realized G R β)
    (cover : B.covers) (i : I) (paired : P.opposite i ≠ i)
    (x : P.Vertex G L d) (hx : x ∈ P.originalPart G L d i) :
    ((P.activeGraph G R).degree x : ℝ) + Spread.misses B x ≤
      d - γ*d/5 + 2*Restore.allowance d := by
  have active := P.part_active G L d hx
  have degree := P.strip_row G (P.host G R) x active
  rw [real.regular x] at degree
  rw [classes.stripped_free cover x active, activeGraph]
  have incidence := classes.incidences (fun _ => P.dormant G L d) x
  linarith only [degree, incidence, classes.misses x, h.reserve_aux i paired x hx]

end
end TotalColoring.Host.Parts
