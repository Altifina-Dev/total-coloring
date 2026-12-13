import TotalColoring.KernelIdle
import TotalColoring.KernelDormant
import TotalColoring.KernelJump
import TotalColoring.KernelShortcut
import TotalColoring.KernelMatch

/-! Complete the two kernels on the full vertex type. The extra
component is disjoint from the physical vertices. -/

namespace TotalColoring.Host.Parts

open Finset Matrix StoppedWalk
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

def extraJump := P.jumpShortcut G (P.jumpMatrix G Q) + idle (P.dormant G L d)

def transition := P.jumpMatrix G Q + P.extraJump G Q

theorem jump_off {x} (hx : x ∈ P.dormant G L d) (y) : P.jumpMatrix G Q x y = 0 := by
  rw [P.jump_apply]
  exact ite_eq_right fun e => e.2.1 ((P.mem_dormant G L d x).mp hx)

theorem shortcut_off {x} (hx : x ∈ P.dormant G L d) (y) :
    P.jumpShortcut G (P.jumpMatrix G Q) x y = 0 :=
  P.jumpShortcut_off G _ (fun _ _ h => P.part_active G L d h ((P.mem_dormant G L d x).mp hx)) y

theorem extra_nn (x y) : 0 ≤ P.extraJump G Q x y :=
  add_nonneg (P.jumpShortcut_nn G _ (P.jump_actual_kernel G Q) x y) (idle_nn _ x y)

theorem extra_sym : (P.extraJump G Q)ᵀ = P.extraJump G Q := by
  rw [extraJump, transpose_add, P.jumpShortcut_sym, idle_sym]

theorem extra_live {x} (hx : x ∈ P.liveZone G L d) (y) : P.extraJump G Q x y = 0 := by
  rw [extraJump, Matrix.add_apply, idle_off _ (P.live_active G L d hx),
    P.jumpShortcut_off G _ (P.live_outside G L d hx), add_zero]

theorem transition_kernel (large : (P.dormant G L d).Nonempty → 2 ≤ (P.dormant G L d).card) :
    Kernel (P.transition G Q) := by
  rw [transition, extraJump, ← add_assoc]
  apply idle_kernel _ (P.jump_kernel G _ (P.jump_actual_kernel G Q)) _ large
  intro x hx y
  rw [Matrix.add_apply, P.jump_off G Q hx, P.shortcut_off G Q hx, add_zero]

variable {F : SimpleGraph (P.Vertex G L d)} (B : Oriented.System.Classes F C) (c : C)

def firstStep := P.matching G B c + idle (P.dormant G L d)

def goodAt (x : P.Vertex G L d) := x ∈ P.liveZone G L d → ¬ B.free c x

def targets := P.liveZone G L d ∪ (univ.filter fun x => ¬ B.free c x)

theorem matching_off (pure : ∀ x, P.aux G L d x → B.free c x)
    {x} (hx : x ∈ P.dormant G L d) (y) : P.matching G B c x y = 0 := by
  have aux := (P.mem_dormant G L d x).mp hx
  refine le_antisymm (le_of_not_gt ?_) (P.matching_nn G B c x y)
  intro pos
  rcases P.matching_pos G B c pos with edge | ⟨_,_,hit,_⟩
  · exact pure x aux y edge
  · exact P.part_active G L d hit aux

theorem first_kernel (pure : ∀ x, P.aux G L d x → B.free c x)
    (large : (P.dormant G L d).Nonempty → 2 ≤ (P.dormant G L d).card) :
    Kernel (P.firstStep G B c) :=
  idle_kernel _ (P.matching_kernel G B c) (fun _ hx => P.matching_off G B c pure hx) large

theorem first_diag (x) : P.firstStep G B c x x = 0 := by
  rw [firstStep, Matrix.add_apply, idle_diag, add_zero]
  refine le_antisymm (le_of_not_gt ?_) (P.matching_nn G B c x x)
  intro pos
  rcases P.matching_pos G B c pos with edge | ⟨i,hi,hx,hy,_⟩
  · exact (B.sub edge).ne rfl
  · exact disjoint_left.mp (P.paired_disjoint G L d i hi) hx hy

theorem first_live {x} (hx : x ∈ P.liveZone G L d) (y) :
    P.firstStep G B c x y = if B.edge c x y then 1 else 0 := by
  rw [firstStep, Matrix.add_apply, idle_off _ (P.live_active G L d hx), add_zero]
  split
  next e => exact P.matching_edge G B c e
  next no =>
    refine le_antisymm (le_of_not_gt ?_) (P.matching_nn G B c x y)
    intro pos
    rcases P.matching_pos G B c pos with edge | ⟨i,hi,hit,_⟩
    · exact no edge
    · exact P.live_outside G L d hx i hi hit

end
end TotalColoring.Host.Parts
