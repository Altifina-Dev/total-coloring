import TotalColoring.KernelGeometry
import TotalColoring.KernelPadded

/-! Uniform row and entry estimates for the completed jump kernel.
All constants are independent of the order of the input graph. -/

namespace TotalColoring.Host.Parts

open Finset Reserve StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

structure WalkInput (N j : ℕ) (γ η : ℝ) : Prop where
  reg : G.IsRegularOfDegree d
  ready : Ready L d
  bounds : P.Bounds G d L
  sizes : P.PairSizes G d η
  jump : Jump (P.host G R) Q (P.lab G R) d N j
  share_eq : share j = γ / 4
  gp : 0 < γ
  gl : γ ≤ 1
  big : 400000 ≤ γ * d
  room : 40*(L+2) ≤ η*(γ*d)

namespace WalkInput

variable {P G R Q} {N j : ℕ} {γ η : ℝ} (h : P.WalkInput G R Q N j γ η)

include h

theorem plenty (ne : (P.dormant G L d).Nonempty) : 2 ≤ (P.dormant G L d).card :=
  le_trans (Nat.succ_le_succ h.ready.pos) (P.dormant_size G L d h.reg h.ready h.bounds ne)

theorem jump_law : Kernel (P.transition G Q) := P.transition_kernel G Q h.plenty

theorem eta_pos : 0 < η :=
  pos_of_mul_pos_left (show 0 < η * d by linarith only [h.sizes.scale]) (Nat.cast_nonneg d)

theorem eighty : 80 ≤ γ * d := by linarith only [h.big]

theorem low (i : I) (hi : P.opposite i ≠ i) :
    9 / 10 * (d:ℝ) ≤ P.jumpMax G (P.jumpMatrix G Q) i := by
  apply P.jumpMax_lower G _ (η := η)
  · linarith only [h.sizes.low i hi, mul_le_mul_of_nonneg_right h.sizes.small (Nat.cast_nonneg d),
      Nat.cast_nonneg (α := ℝ) d]
  · exact P.jump_total G R Q h.jump h.share_eq h.eighty h.bounds h.eta_pos.le h.room i hi
      (h.sizes.load i hi)

theorem apart (i : I) (x) (hx : x ∈ P.originalPart G L d i)
    (y) (hy : y ∈ P.originalPart G L d (P.opposite i)) : P.jumpMatrix G Q x y = 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  rw [P.jump_apply]
  exact ite_eq_right fun e => ((P.original_part G R hu v).mp (h.jump.sub e.1)).2 hv

theorem jump_cap (x y) : P.transition G Q x y ≤ 5 / (γ * d) := by
  rw [transition, extraJump, ← add_assoc, Matrix.add_apply]
  by_cases hx : x ∈ P.dormant G L d
  · rw [Matrix.add_apply, P.jump_off G Q hx, P.shortcut_off G Q hx, zero_add, zero_add]
    refine (idle_cap _ h.ready.pos (P.dormant_size G L d h.reg h.ready h.bounds) x y).trans ?_
    have dp := h.ready.pos
    have gp := h.gp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.gl (Nat.cast_nonneg d), Nat.cast_nonneg (α := ℝ) d]
  · rw [idle_off _ hx, add_zero]
    exact P.jump_entry_bound G _ (P.jump_actual_kernel G Q) h.ready.pos h.gp h.gl h.low
      (P.jump_entry G R Q h.jump h.share_eq h.eighty) (fun i _ => h.apart i) x y

theorem jump_cross (i : I) (hi : P.opposite i ≠ i) (x) (hx : x ∈ P.originalPart G L d i)
    (y) (hy : y ∈ P.originalPart G L d (P.opposite i)) :
    0.99 / P.width i ≤ P.transition G Q x y := by
  have est := P.jumpShortcut_bounds G _ (P.jump_actual_kernel G Q) h.ready.pos hi hx hy
    (h.low i hi) (P.jumpMax_upper G _ (P.jump_actual_kernel G Q) i)
    (P.jump_paired G R Q h.jump h.share_eq h.big h.reg h.bounds i hi x hx)
    (P.jump_paired G R Q h.jump h.share_eq h.big h.reg h.bounds _ (P.inv.injective.ne hi) y hy)
  rw [transition, Matrix.add_apply, h.apart i x hx y hy, zero_add, extraJump, Matrix.add_apply,
    show (0.99:ℝ) = 99/100 by norm_num]
  exact est.1.trans (le_add_of_nonneg_right (idle_nn _ x y))

end WalkInput
end
end TotalColoring.Host.Parts
