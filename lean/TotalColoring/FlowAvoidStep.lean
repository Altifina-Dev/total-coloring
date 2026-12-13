import TotalColoring.FlowAvoidTrace
import TotalColoring.KernelInput

/-! One-step costs on the prepared host. The idle component of each
kernel only joins auxiliary vertices, which transfers never visit. -/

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

private theorem avoid_sum {X : Type} [DecidableEq X] (U W : Finset X)
    (f : X → ℝ) {a p : ℝ} (pp : 0 ≤ p) (few : ((W ∩ U).card : ℝ) ≤ a)
    (support : ∀ y ∈ U, 0 < f y → y ∈ W ∧ f y ≤ p) :
    ∑ y ∈ U, f y ≤ a*p := by
  calc
    _ ≤ ∑ y ∈ U, if y ∈ W then p else 0 := by
      refine sum_le_sum fun y hy => ?_
      rcases lt_or_ge 0 (f y) with pos | no
      · obtain ⟨hit, le⟩ := support y hy pos
        rwa [ite_eq_left hit]
      · split
        · exact no.trans pp
        · exact no
    _ ≤ a*p := by
      rw [sum_ite_mem, inter_comm, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right few pp

omit [Fintype V] [Fintype I] in
private theorem avoid_part (U : Finset (P.Vertex G L d)) (x : P.Vertex G L d)
    (f : P.Vertex G L d → ℝ) {a p : ℝ} (ap : 0 ≤ a) (pp : 0 ≤ p)
    (few : ∀ i, P.opposite i ≠ i → ((P.originalPart G L d i ∩ U).card : ℝ) ≤ a)
    (support : ∀ y ∈ U, 0 < f y → f y ≤ p ∧
      ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i ∧
        y ∈ P.originalPart G L d (P.opposite i)) :
    ∑ y ∈ U, f y ≤ a*p := by
  by_cases hit : ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i
  · obtain ⟨i, hi, hx⟩ := hit
    apply avoid_sum U _ f pp (few (P.opposite i) (P.inv.injective.ne hi))
    intro y hy pos
    obtain ⟨le, k, _, xk, yk⟩ := support y hy pos
    exact ⟨(P.originalPart_unique G L d xk hx) ▸ yk, le⟩
  refine le_trans (sum_nonpos fun y hy => ?_) (mul_nonneg ap pp)
  by_contra! pos
  obtain ⟨_, k, hk, xk, _⟩ := support y hy pos
  exact hit ⟨k, hk, xk⟩

private theorem avoid_idle (x y : P.Vertex G L d) (hy : ¬ P.aux G L d y) :
    idle (P.dormant G L d) x y = 0 := by
  have off : y ∉ P.dormant G L d := mt (P.mem_dormant G L d y).mp hy
  exact (congrArg (fun A : Matrix _ _ ℝ => A y x) (idle_sym (P.dormant G L d))).trans
    (idle_off _ off x)

variable (H : Transfers (P.Vertex G L d) (Fin r)) {a : ℝ} (ap : 0 ≤ a)
    (physical : ∀ c y, y ∈ H.used c → ¬P.aux G L d y)
    (parts : ∀ c i, P.opposite i ≠ i → ((P.originalPart G L d i ∩ H.used c).card : ℝ) ≤ a)

include h ap physical parts

include early half in
theorem avoid_first (closed : ∀ c x y, B.edge c x y → y ∈ H.used c → x ∈ H.used c)
    (c : Fin r) (x) (hx : x ∉ H.used c) :
    ∑ y ∈ H.used c, P.firstStep G B c x y ≤ a*(3/d) := by
  refine avoid_part (H.used c) x _ ap (by positivity) (parts c) ?_
  intro y hy pos
  rw [firstStep, Matrix.add_apply, avoid_idle x y (physical c y hy), add_zero] at pos ⊢
  rcases P.matching_pos G B c pos with edge | ⟨i, hi, xi, yi, fx, fy⟩
  · exact (hx (closed c x y edge hy)).elim
  refine ⟨?_, i, hi, xi, yi⟩
  rw [P.matching_shortcut G B c hi xi yi fx fy]
  have low : 99/100*(d:ℝ) ≤ P.width i := (h.sizes.low i hi).trans (le_max_left _ _)
  have size := h.sizes.free early half h.reg c i hi
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr h.ready.pos
  have free : 0 < P.freeCount G B c i := by linarith only [dp, low, size]
  rw [div_le_div_iff₀ (lt_max_of_lt_left free) dp]
  linarith only [dp, low, size, le_max_left (P.freeCount G B c i)
    (P.freeCount G B c (P.opposite i))]

theorem avoid_jump (nbrs : ∀ c x, (((P.host G R).neighborFinset x ∩ H.used c).card : ℝ) ≤ a)
    (c : Fin r) (x) : ∑ y ∈ H.used c, P.transition G Q x y ≤ 2*a*(5/(γ*d)) := by
  have gp := h.gp
  have pp : 0 ≤ 5/(γ*d) := by positivity
  have actual : ∑ y ∈ H.used c, P.jumpMatrix G Q x y ≤ a*(5/(γ*d)) := by
    refine avoid_sum (H.used c) _ _ pp (nbrs c x) ?_
    intro y _ pos
    exact ⟨((P.host G R).mem_neighborFinset x y).mpr
      (h.jump.sub ((P.jump_positive G Q x y).mp pos).1),
      (le_add_of_nonneg_right (P.extra_nn G Q x y)).trans (h.jump_cap x y)⟩
  have extra : ∑ y ∈ H.used c, P.extraJump G Q x y ≤ a*(5/(γ*d)) := by
    refine avoid_part (H.used c) x _ ap pp (parts c) ?_
    intro y hy pos
    refine ⟨(le_add_of_nonneg_left ((P.jump_actual_kernel G Q).nn x y)).trans (h.jump_cap x y), ?_⟩
    rw [extraJump, Matrix.add_apply, avoid_idle x y (physical c y hy), add_zero] at pos
    exact P.jumpShortcut_pos G _ pos
  simp only [transition, Matrix.add_apply, sum_add_distrib]
  exact (add_le_add actual extra).trans_eq (by ring)

end
end TotalColoring.Host.Parts.WalkInput
