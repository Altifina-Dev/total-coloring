import TotalColoring.FlowAllocate
import TotalColoring.FlowSimple
import TotalColoring.FlowEnergyMass

/-! Section 7, Step 3. Simultaneous endpoint distributions for
all nonexceptional starting vertices in one early color. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d r : ℕ}
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r))

def starts (z : ℝ) (c : Fin r) :=
  ((P.liveZone G L d).filter (B.free c)).filter fun x => P.exception G Q z x = none

theorem starts_missed (z : ℝ) (c : Fin r) (x) (hx : x ∈ P.starts G Q B z c) :
    ¬ P.goodAt G B c x := by
  obtain ⟨hl,hm⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact fun good => good hl hm

variable {P G Q B} {γ η s m e b l z : ℝ} {N j : ℕ} {R : P.Rows G L d}
    (h : P.WalkInput G R Q N j γ η)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (half : d ≤ 2*r) (lp : 0 < l)

def shortLength (m γ e b l : ℝ) := flowLength γ l (returnTime m γ e b l)

def ShortBudget (L γ : ℝ) (d n : ℕ) : Prop :=
  n * (2 * (58 * (L+2)/(γ*d)) + (2*85^4 * (d:ℝ)^((1:ℝ)/3)) * (5/(γ*d)) +
    4*(5/(γ*d))*n) ≤ 1/4

include h early half lp

theorem WalkInput.distribution (budget : ShortBudget L γ d (shortLength m γ e b l))
    (c : Fin r) :
    ∃ p, Flow.Allocated (P.starts G Q B z c)
      (pairWeight (P.transition G Q) (P.firstStep G B c) (shortLength m γ e b l)) p
      (1024*(6*85^4)/(l*d)) := by
  let n := shortLength m γ e b l
  have hn : 0 < n := flowLength_pos h.gp lp
    ((by decide : 0 < 2).trans_le (returnTime_two m γ e b l))
  have a := h.data early half zero_lt_one le_rfl le_rfl zero_le_one c
  refine Flow.distribute (by positivity) (a.pair_nn n) ?_ ?_
  · intro x _
    refine le_trans ?_ (a.pair_lower h.jump_cap hn x)
    unfold ShortBudget at budget
    linarith only [budget]
  intro X sub Z small
  have inside := sub.trans (filter_subset _ _)
  have plain := fun x hx => (mem_filter.mp (sub (show x ∈ X from hx))).2
  have energy := h.flow_energy_sum early lp c X inside plain
  refine le_trans ?_ (mass_of_energy _ X Z energy small)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => a.pair_upper n x y

end
end TotalColoring.Host.Parts
