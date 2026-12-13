import TotalColoring.KernelInput

/-! Lower bounds on the rows of the two kernels. Only the
vertices of the live zone missed by the given color have zero
matching mass. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)

include h

theorem jump_floor (x) : 1 - 58 * (L+2) / (γ * d) ≤ ∑ y, P.transition G Q x y := by
  have lp := h.ready.scale
  have den : 0 < γ * d := by linarith only [h.big]
  by_cases aux : x ∈ P.dormant G L d
  · simp only [transition, extraJump, Matrix.add_apply, P.jump_off G Q aux,
      P.shortcut_off G Q aux, zero_add, idle_row _ aux (h.plenty ⟨x,aux⟩)]
    exact sub_le_self _ (div_nonneg (by linarith only [lp]) den.le)
  rcases P.active_cases G L d (mt (P.mem_dormant G L d x).mpr aux) with hx | ⟨i,hi,hx⟩
  · simp only [transition, Matrix.add_apply, P.extra_live G Q hx, add_zero]
    exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (by linarith only [lp] : (16 : ℝ) ≤ 58 * (L+2)) den.le) _)
      (P.jump_live G R Q h.jump h.share_eq h.eighty x hx)
  simp only [transition, extraJump, Matrix.add_apply, idle_off _ aux, add_zero]
  have gap := P.jump_difference G R Q h.jump h.share_eq h.eighty h.reg h.bounds h.eta_pos.le
    (by linarith only [lp,h.sizes.small]) i hi (h.sizes.load i hi)
    (h.sizes.load _ (P.inv.injective.ne hi))
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
    (by linarith only [lp] : 57 * (L+2) ≤ 58 * (L+2)) den.le) _)
    (P.jump_row_lower G _ (P.jump_actual_kernel G Q) h.ready.pos lp h.gp hi hx (h.low i hi) gap)

variable {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)

omit h [Fintype V] [Fintype I] in
theorem clean (c : Fin r) (x) (aux : P.aux G L d x) : B.free c x := by
  intro y edge
  obtain ⟨_, hit⟩ := B.sub edge
  exact hit.2.1 aux

theorem first_law (c : Fin r) : Kernel (P.firstStep G B c) :=
  P.first_kernel G B c (clean c) h.plenty

include early half

theorem first_floor (c : Fin r) (x) (good : P.goodAt G B c x) :
    1 - 58 * (L+2) / (γ * d) ≤ ∑ y, P.firstStep G B c x y := by
  have lp := h.ready.scale
  have den : 0 < γ * d := by linarith only [h.big]
  have unit := sub_le_self (1:ℝ) (div_nonneg (show 0 ≤ 58 * (L+2) by linarith only [lp]) den.le)
  by_cases aux : x ∈ P.dormant G L d
  · simp only [firstStep, Matrix.add_apply, P.matching_off G B c (clean c) aux, zero_add,
      idle_row _ aux (h.plenty ⟨x,aux⟩)]
    exact unit
  simp only [firstStep, Matrix.add_apply, idle_off _ aux, add_zero]
  by_cases free : B.free c x
  · obtain ⟨i,hi,hx⟩ := (P.active_cases G L d (mt (P.mem_dormant G L d x).mpr aux)).resolve_left
      (fun hit => good hit free)
    have low := h.sizes.width_low i hi
    have dn := Nat.cast_nonneg (α := ℝ) d
    have mp : 0 < P.width i := by
      have dp := h.ready.degree
      linarith only [dp,low]
    have cost : 4 / P.width i ≤ 58 * (L+2) / (γ*d) := by
      rw [div_le_div_iff₀ mp den]
      linarith only [low,dn,mul_le_mul_of_nonneg_right h.gl dn,
        mul_le_mul_of_nonneg_right lp mp.le]
    exact (sub_le_sub_left cost _).trans (P.matching_lower G B c hi hx free mp
      (h.sizes.free early half h.reg c i hi) ((early.discrepancy i hi).1 c))
  · rwa [P.matching_occupied G B c free]

end
end TotalColoring.Host.Parts.WalkInput
