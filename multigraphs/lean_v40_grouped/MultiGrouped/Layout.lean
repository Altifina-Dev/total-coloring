import MultiGrouped.Trace
import MultiGrouped.Legal
import MultiGrouped.Mass
import MultiGrouped.PlanLayer
import MultiComparison.Layout

/-! The projected host of a single copy supplies the layout for the
comparison proof. Only the original extraction, the support and
the specified numerical bounds enter this construction. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

namespace Setup

variable (R : Setup B S p)

theorem imbalance (reg : ∀ x, G.deg x = d) (dp : 0 < d) (i : J)
    (hr : (part R.plan i false).Nonempty) :
    ((part R.plan i true).card:ℝ) - (part R.plan i false).card =
      R.plan.signed univ i / d := by
  rw [signed_eq,R.part_eq,R.part_eq]
  rw [R.part_eq] at hr
  apply (eq_div_iff (Nat.cast_pos (α := ℝ) |>.mpr dp).ne').mpr
  rw [mul_comm]
  exact (S.signed B reg i hr).symm

theorem right_pos (i : J) (hr : (part R.plan i false).Nonempty) : (B.label i).r ≠ 0 := by
  rw [R.part_eq,← card_pos,B.card_shore] at hr
  exact Nat.ne_of_gt hr

variable [Fintype F] [DecidableRel G.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} {Y : G.Extraction d n N m α r a β γ}
    {L : Y.later.Tests}

theorem layout (reg : ∀ x, G.deg x = d) (hm : H.mu ≤ μ)
    (pad : Padding C H R.W R.N d μ)
    (ext : ∀ x, P.exterior x → x ∈ (Y.later.absorb L).exterior G d)
    (body : ∀ i, ∃ t, C.body i = Y.later.enlarged_union L {t})
    (size : ∀ i, (d:ℝ)/(2*μ) ≤ (C.body i).card ∧ ((C.body i).card:ℝ) ≤ 1.06*d)
    (weight : ∀ i, Grouping.weight (P := P) G (C.body i) ≤ 2*R.η*d^2) :
    R.frame.Layout Y L R.η θ := by
  refine ⟨?_,fun i => (size i).2,fun i => (size i).1,?_,?_,?_,R.regular,R.legal hm,
    R.planned.heavy,R.planned.home,R.pad_sub,pad.ends_pad S B,R.planned.saved,
    pad.sparse_pad S B,pad.other_pad S B,fun e _ => R.planned.real e,
    fun _ _ _ _ _ => rfl,?_,?_,?_,?_,R.imbalance reg Y.positive⟩
  · intro c
    refine ⟨R.trace c,⟨?_,?_⟩,fun e _ hx _ _ => R.cover reg c e hx⟩
    · intro u hu
      rw [R.exterior] at hu
      exact ext u ((B.exterior_iff u).mp hu)
    · intro i _
      obtain ⟨t,ht⟩ := body i
      exact ⟨t,(R.original_body i).trans ht⟩
  · intro i
    rw [R.block,B.card_block]
    exact (B.label i).parity
  · intro i
    rw [R.block]
    exact (S.total B i).trans_le (weight i)
  · intro I few x hx off
    have out : x ∈ (B.sites U).exterior := by
      rw [← R.exterior]
      exact mem_sdiff.mpr ⟨mem_union_left _ hx,off⟩
    rw [R.planned.reps]
    exact R.planned.light I few x hx out
  · intro i
    rw [R.part_eq,B.card_shore]
    exact (B.label i).large
  · intro i hr
    rw [R.part_eq,B.card_shore]
    exact ((B.label i).paired (R.right_pos i hr)).1
  · intro i hr
    rw [R.part_eq,R.part_eq,B.card_shore,B.card_shore]
    exact ((B.label i).paired (R.right_pos i hr)).2.1
  · rintro (x | ⟨i,t⟩) hx hw
    · exact ((mem_union.mp ((R.reg _).mpr rfl)).elim hx hw).elim
    · exact S.rep_bound B i t

end Setup
end
end MultiTotal.Graph
