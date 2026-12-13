import TotalColoring.FlowDirect
import TotalColoring.FlowDistribution
import TotalColoring.FlowMenu

/-! A single table of choices, including both types of transfers. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d r : ℕ}
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r))

def misses (c : Fin r) := (P.liveZone G L d).filter (B.free c)

def TransferLaw (z l : ℝ) {n : ℕ} (T : Flow.Table (P.misses G B) n) : Prop :=
  T.direct = P.directProb G Q z B ∧
  ∀ c, Flow.Allocated (P.starts G Q B z c)
    (pairWeight (P.transition G Q) (P.firstStep G B c) n) (T.long c)
      (1024*(6*85^4)/(l*d))

variable {P G Q B} {γ η s m e b l z : ℝ} {N j : ℕ} {R : P.Rows G L d}
    (h : P.WalkInput G R Q N j γ η)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (half : d ≤ 2*r) (lp : 0 < l)

include h early half lp

theorem WalkInput.table (budget : ShortBudget L γ d (shortLength m γ e b l))
    (small : 60 * η ≤ z * γ) :
    ∃ T : Flow.Table (P.misses G B) (shortLength m γ e b l), P.TransferLaw G Q B z l T := by
  choose p hp using h.distribution early half lp budget
  let T : Flow.Table (P.misses G B) (shortLength m γ e b l) :=
    { direct := P.directProb G Q z B
      long := p
      first := P.direct_nn G Q z B
      second := fun c => (hp c).nn
      total := by
        intro c x hx
        have free := (mem_filter.mp hx).2
        cases exc : P.exception G Q z x with
        | none =>
          have off (y) : P.directProb G Q z B c x y = 0 := by
            refine le_antisymm (le_of_not_gt fun pos => ?_) (P.direct_nn G Q z B c x y)
            obtain ⟨_,_,_,_,_,S,hs,_⟩ := P.direct_support G Q z B c pos
            rw [exc] at hs
            contradiction
          rw [sum_eq_zero (fun y _ => off y), zero_add]
          exact (hp c).row x (mem_filter.mpr ⟨hx,exc⟩)
        | some S =>
          have out : x ∉ P.starts G Q B z c := fun he => by
            have he' := (mem_filter.mp he).2
            rw [exc] at he'
            contradiction
          rw [h.direct_sum early half small c free exc]
          simp only [(hp c).off x out, sum_const_zero, add_zero] }
  exact ⟨T,rfl,hp⟩

end
end TotalColoring.Host.Parts
