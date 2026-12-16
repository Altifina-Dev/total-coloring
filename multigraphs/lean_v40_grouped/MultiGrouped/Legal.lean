import MultiGrouped.Run
import MultiFactors.Ground

/-! Regular pairs keep the original multiplicity bound. The two
distinguished bits continue to count virtual and artificial names
in every subset of the initial edge set. -/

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

theorem legal [Fintype F] (hm : H.mu ≤ μ) : R.frame.Legal R.frame.A := by
  constructor
  · intro e _
    exact ⟨fun _ => rfl,fun _ => R.planned.real e⟩
  · intro x hx y hy
    have xi := (R.reg x).mp hx
    have yi := (R.reg y).mp hy
    rcases x with x | x
    · rcases y with y | y
      · exact (card_le_card inter_subset_left).trans (S.mult B hm x y)
      · contradiction
    · contradiction
  · intro x hx
    obtain ⟨i,hi⟩ := R.virt x hx
    have eq (D : Finset ↥A) :
        R.plan.cl D x i = ((S.graph B).star (D ∩ R.frame.virtual) x).card := by
      unfold Plan.cl
      rw [R.planned.labels]
      apply congrArg card
      ext e
      simp only [mem_filter,mem_star,mem_inter,hi,frame,Padding.virtual,mem_univ,true_and]
      tauto
    exact ⟨i,eq _,fun D _ => eq D⟩
  · intro x _
    obtain ⟨i,hi⟩ := R.art x
    have empty (D : Finset ↥A) : R.plan.cl D x i = 0 := by
      simp [Plan.cl,R.planned.labels,hi]
    refine ⟨i,empty _,fun D _ => ?_⟩
    rw [empty]
    have eq : D.filter R.plan.realEdge = D := filter_true_of_mem fun e _ => R.planned.real e
    simp [eq,star]

end Setup
end
end MultiTotal.Graph
