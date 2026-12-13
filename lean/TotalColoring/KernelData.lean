import TotalColoring.KernelFloor

/-! The two concrete matrices supply the input law for the stopped
walk. The per-color neighborhood tests bound the jumps into the
zero rows of the matching matrix. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
variable {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)

theorem real_miss (c : Fin r) (x) (bad : ¬P.goodAt G B c x) :
    x ∈ P.liveZone G L d ∧ B.free c x := by
  simpa only [goodAt, not_imp, not_not] using bad

theorem first_zero (c : Fin r) (x) (bad : ¬P.goodAt G B c x) (y) :
    P.firstStep G B c x y = 0 := by
  obtain ⟨hx,free⟩ := real_miss c x bad
  rw [P.first_live G B c hx, ite_eq_right (free y)]

theorem first_support (c : Fin r) (x) (hx : x ∈ P.liveZone G L d) (y)
    (hy : y ∉ P.targets G B c) : P.firstStep G B c x y = 0 := by
  rw [P.first_live G B c hx]
  exact ite_eq_right fun e => hy (mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, fun free => free x (B.symm e)⟩))

include h early

theorem few (c : Fin r) (x) :
    ∃ T : Finset (P.Vertex G L d), (T.card : ℝ) ≤ 2*85^4 * (d:ℝ)^((1:ℝ)/3) ∧
      ∀ y, ¬P.goodAt G B c y → y ∉ T → P.jumpMatrix G Q x y = 0 := by
  refine ⟨_, early.spread.size c _ (P.watch_neighbor G R x), ?_⟩
  intro y bad no
  obtain ⟨hy,free⟩ := real_miss c y bad
  rw [P.jump_apply]
  exact ite_eq_right fun e => no (mem_filter.mpr ⟨mem_inter.mpr
    ⟨((P.host G R).mem_neighborFinset x y).mpr (h.jump.sub e.1),hy⟩,free⟩)

include half

theorem data {σ t : ℝ} (sp : 0 < σ) (sl : σ ≤ 1) (tn : 0 ≤ t) (tl : t ≤ 1)
    (c : Fin r) :
    JumpData (P.liveZone G L d) (P.firstStep G B c) (P.jumpMatrix G Q) (P.extraJump G Q)
      (P.goodAt G B c) σ t (58*(L+2)/(γ*d)) (2*85^4 * (d:ℝ)^((1:ℝ)/3)) (5/(γ*d)) := by
  have lp := zero_lt_one.trans_le h.ready.scale
  have gp := h.gp
  have first := h.first_law (B := B) c
  have second := P.jump_actual_kernel G Q
  refine ⟨sp, sl, tn, tl, by positivity, by positivity, by positivity, first.nn, second.nn,
    P.extra_nn G Q, first.sym, second.sym, P.extra_sym G Q, first.row,
    h.first_floor early half c, ?_, ?_, fun _ hx => P.extra_live G Q hx,
    fun x bad => (real_miss c x bad).1, P.jump_entry G R Q h.jump h.share_eq h.eighty,
    h.few early c⟩
  · intro x
    simpa only [transition, Matrix.add_apply, sum_add_distrib] using h.jump_law.row x
  · intro x
    simpa only [transition, Matrix.add_apply, sum_add_distrib] using h.jump_floor x

end
end TotalColoring.Host.Parts.WalkInput
