import TotalColoring.ReturnDiagonalScale
import TotalColoring.ReturnLoss
import TotalColoring.KernelRich

/-! Section 7, Step 1. The jump matrix has small even return
probability at every nonexceptional live vertex. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Matrix StoppedWalk
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η : ℝ} {d N j : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    [DecidableEq (P.Vertex G L d)]
    (h : P.WalkInput G R Q N j γ η) {m e b l ε₀ : ℝ}

include h

theorem return_diagonal (hp : P.Rich G Q (P.liveZone G L d) m e b)
    (bp : 0 < b) (e0 : 0 ≤ ε₀) (scale : 2.5 * b ≤ min e m)
    (lp : 1 ≤ l) (width : 12 * l ≤ m) (small : e ≤ γ ^ 2 / (150 * l))
    (tiny : ε₀ ≤ γ / (45 * m * l)) (x : P.Vertex G L d) (live : x ∈ P.liveZone G L d)
    (hne : ∀ i, P.opposite i ≠ i →
      ∑ y ∈ P.originalCore G L d i, P.transition G Q x y ≤ ε₀) :
    (P.transition G Q ^ (2 * returnTime m γ e b l)) x x ≤ 1 / (l * d) := by
  have gp := h.gp
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr h.ready.pos
  have lp' := zero_lt_one.trans_le lp
  have ep : 0 < e := by linarith only [bp, (le_min_iff.mp scale).1]
  have mp : 0 < m := by linarith only [bp, (le_min_iff.mp scale).2]
  have el : e ≤ 1 := by
    refine small.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith only [pow_le_one₀ gp.le h.gl (n := 2), lp]
  have reduced : b * e ≤ b := mul_le_of_le_one_right bp.le el
  have enough : 4 ≤ 1 / (3 * l) / d * (m * d) := by
    field_simp
    linarith only [width]
  have cuts (U : Finset (P.Vertex G L d)) (size : (U.card : ℝ) ≤ m * d)
      (many : e * d ≤ ((U ∩ P.liveZone G L d).card : ℝ)) :
      b * e * d ≤ cut (P.transition G Q) U := by
    refine (mul_le_mul_of_nonneg_right reduced dp.le).trans (hp U size ?_)
    convert! many using 3
    ext y
    simp
  have light := h.jump_mass e0
    ((mul_le_mul_of_nonneg_left reduced (by norm_num : (0 : ℝ) ≤ 2.5)).trans scale)
    x live hne
  obtain ⟨ℓ, steps, loss⟩ := return_loss_scale mp gp ep bp lp' dp
  refine le_trans ?_ (return_bound_scale mp gp lp' dp small tiny)
  exact h.jump_law.return_bound x (P.liveZone G L d) (by positivity) (by positivity)
    (by positivity) enough h.jump_cap (returnTime_two m γ e b l) steps loss cuts light

end TotalColoring.Host.Parts.WalkInput
