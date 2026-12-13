import TotalColoring.FlowSupport
import TotalColoring.FlowWatchUsed

/-! The alternating tail of any transfer stays in the physical zone.
A matching edge meeting the tail lies wholly in the tail. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Oriented.System
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)

include h in
theorem jump_physical {x y : P.Vertex G L d} (hx : ¬P.aux G L d x)
    (jump : 0 < P.transition G Q x y) : ¬P.aux G L d y := by
  intro hy
  have off := (P.mem_dormant G L d y).mpr hy
  rw [h.jump_law.flip x y, transition, extraJump, Matrix.add_apply, Matrix.add_apply,
    P.jump_off G Q off, P.shortcut_off G Q off, zero_add, zero_add] at jump
  exact hx ((P.mem_dormant G L d x).mp (idle_hit _ jump).2.1)

private theorem paired_step (c : Fin r) {x y : P.Vertex G L d} (hx : ¬P.aux G L d x)
    (step : 0 < P.firstStep G B c x y) :
    ¬P.aux G L d y ∧ (∀ u, B.edge c u x → u = y) ∧ (∀ u, B.edge c u y → u = x) := by
  have live := mt (P.mem_dormant G L d x).mp hx
  rw [firstStep, Matrix.add_apply, idle_off _ live, add_zero] at step
  rcases P.matching_pos G B c step with edge | ⟨i, _, _, yi, fx, fy⟩
  · exact ⟨fun aux => clean c y aux x (B.symm edge),
      fun _ e => B.unique (B.symm e) edge,
      fun _ e => B.unique (B.symm e) (B.symm edge)⟩
  exact ⟨P.part_active G L d yi, fun _ e => (fx _ (B.symm e)).elim,
    fun _ e => (fy _ (B.symm e)).elim⟩

include h in
theorem alternating_closed (c : Fin r) {x y : P.Vertex G L d} {s : List (P.Vertex G L d)}
    (alt : Alternates (P.firstStep G B c) (P.transition G Q) x y s)
    (hx : ¬P.aux G L d x) :
    ∀ v ∈ s, ¬P.aux G L d v ∧ ∀ u, B.edge c u v → u ∈ s := by
  induction alt with
  | @last x y step =>
    obtain ⟨hy, left, right⟩ := paired_step c hx step
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨hx, fun u e => by simp [left u e]⟩
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨hy, fun u e => by simp [right u e]⟩
  | @step x z w y tail step jump _ ih =>
    obtain ⟨hz, left, right⟩ := paired_step c hx step
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨hx, fun u e => by simp [left u e]⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨hz, fun u e => by simp [right u e]⟩
    obtain ⟨hv', all⟩ := ih (h.jump_physical hz jump) v hv
    exact ⟨hv', fun u e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (all u e))⟩

end
end TotalColoring.Host.Parts.WalkInput
