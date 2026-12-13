import TotalColoring.KernelCutActive
import TotalColoring.KernelData
import TotalColoring.KernelRound

/-! A small jump cut yields a physical set with a small actual
edge boundary, containing paired cores in their entirety. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical symmDiff
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)

variable {m b : ℝ}

include h

theorem rounded (reg : (P.host G R).IsRegularOfDegree d) (bp : 0 < b)
    (tiny : 2.5 * b ≤ m) (window : ∀ a : ℕ, (a : ℝ) ≤ 2*m*d → a ≤ N)
    (scale : (5 + 46 * Split.err d) * (N : ℝ) ≤ γ * b * d ^ 2 / 2)
    (U : Finset (P.Vertex G L d)) (size : (U.card : ℝ) ≤ m*d)
    (small : cut (P.transition G Q) U < b*d) :
    ∃ T : Finset (P.Vertex G L d), (∀ x ∈ T, ¬P.aux G L d x) ∧
      (∀ i, P.opposite i ≠ i →
        P.originalCore G L d i ⊆ T ∨ Disjoint (P.originalCore G L d i) T) ∧
      (T.card : ℝ) ≤ 2*m*d ∧
      Extraction.cut (P.strip G L d (P.host G R)) T ≤ 6*b*(d:ℝ)^2 ∧
      ∀ (C : Type) (F : SimpleGraph (P.Vertex G L d)) (B : Oriented.System.Classes F C)
        (c : C), (∀ x, P.aux G L d x → B.free c x) →
          ((U ∩ P.targets G B c).card : ℝ) ≤ ((T ∩ P.targets G B c).card : ℝ) + 2.5*b*d := by
  have pos (i) (hi : P.opposite i ≠ i) : 0 < P.width i := by
    linarith only [h.sizes.width_low i hi,h.ready.degree]
  obtain ⟨W, _, whole, change, bound⟩ :=
    P.round_cut G _ h.jump_law P.width pos (h.sizes.width_bound h.reg) h.jump_cross U
  let T := W \ P.dormant G L d
  have phys (x) (hx : x ∈ T) : ¬P.aux G L d x :=
    mt (P.mem_dormant G L d x).mpr (mem_sdiff.mp hx).2
  have delta : ((U ∆ W).card : ℝ) ≤ 2.5*b*d := by linarith only [change, small]
  have sub : T ⊆ U ∪ (U ∆ W) := by
    intro x hx
    by_cases inU : x ∈ U
    · exact mem_union_left _ inU
    · exact mem_union_right _ (mem_symmDiff.mpr (.inr ⟨(mem_sdiff.mp hx).1,inU⟩))
  have card : (T.card : ℝ) ≤ 2*m*d := by
    have le := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at le
    linarith only [le,delta,size,mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg d)]
  refine ⟨T,phys,P.whole_active G whole,card,
    P.jump_actual_cut G R Q h.jump h.share_eq reg h.gp bp scale T (window _ card) phys ?_,?_⟩
  · exact (P.cut_active G Q W).trans_lt (by linarith only [bound,small])
  · intro C F B c pure
    have le := Nat.cast_le (α := ℝ) |>.mpr (P.target_count G B c pure U W)
    rw [Nat.cast_add] at le
    exact le.trans (add_le_add le_rfl delta)

end
end TotalColoring.Host.Parts.WalkInput
