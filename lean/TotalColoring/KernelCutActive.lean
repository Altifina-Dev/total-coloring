import TotalColoring.KernelInput
import TotalColoring.KernelCutDegree
import TotalColoring.KernelRoundCost

/-! Removing unused vertices after rounding cannot increase
the contribution of actual jump edges to a cut. -/

namespace TotalColoring.Host.Parts

open Finset StoppedWalk
open scoped Classical symmDiff
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

theorem cut_active [DecidableEq (P.Vertex G L d)] (U : Finset (P.Vertex G L d)) :
    cut (P.jumpMatrix G Q) (U \ P.dormant G L d) ≤ cut (P.transition G Q) U := by
  let Z := P.dormant G L d
  let F := P.jumpMatrix G Q
  have h := P.jump_actual_kernel G Q
  have row (x : P.Vertex G L d) :
      ∑ y ∈ (U \ Z)ᶜ, F x y = ∑ y ∈ Uᶜ, F x y := by
    symm
    refine sum_subset (compl_subset_compl.mpr sdiff_subset) ?_
    intro y hy miss
    have mem : y ∈ Z := by
      by_contra outside
      exact mem_compl.mp hy (mem_sdiff.mpr ⟨not_not.mp (mt mem_compl.mpr miss),outside⟩)
    have eq : F y x = F x y := congrArg (fun M => M x y) h.sym
    rw [← eq]
    exact P.jump_off G Q mem x
  rw [cut_sum,cut_sum]
  calc
    _ = ∑ x ∈ U \ Z, ∑ y ∈ Uᶜ, F x y := sum_congr rfl fun x _ => row x
    _ ≤ ∑ x ∈ U, ∑ y ∈ Uᶜ, F x y := sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun x _ _ => sum_nonneg fun y _ => h.nn x y
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      le_add_of_nonneg_right (P.extra_nn G Q x y)

theorem whole_active {U : Finset (P.Vertex G L d)}
    (whole : ∀ i, P.opposite i ≠ i →
      P.originalCore G L d i ⊆ U ∨ Disjoint (P.originalCore G L d i) U)
    (i : I) (hi : P.opposite i ≠ i) :
    P.originalCore G L d i ⊆ U \ P.dormant G L d ∨
      Disjoint (P.originalCore G L d i) (U \ P.dormant G L d) := by
  rcases whole i hi with sub | sep
  · left
    intro x hx
    refine mem_sdiff.mpr ⟨sub hx, fun mem => ?_⟩
    have aux := (P.mem_dormant G L d x).mp mem
    rcases mem_union.mp hx with a | b
    · exact P.part_active G L d a aux
    · exact P.part_active G L d b aux
  · exact .inr (sep.mono_right sdiff_subset)

variable {F : SimpleGraph (P.Vertex G L d)} (B : Oriented.System.Classes F C)

theorem active_targets (c : C) (pure : ∀ x, P.aux G L d x → B.free c x)
    {x} (hx : x ∈ P.targets G B c) : x ∉ P.dormant G L d := by
  rcases mem_union.mp hx with live | occupied
  · exact P.live_active G L d live
  · exact fun hz => (mem_filter.mp occupied).2 (pure x ((P.mem_dormant G L d x).mp hz))

theorem target_count (c : C) (pure : ∀ x, P.aux G L d x → B.free c x)
    (U T : Finset (P.Vertex G L d)) :
    (U ∩ P.targets G B c).card ≤ ((T \ P.dormant G L d) ∩ P.targets G B c).card +
      (U ∆ T).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hu,hw⟩ := mem_inter.mp hx
  by_cases ht : x ∈ T
  · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr
      ⟨ht,P.active_targets G B c pure hw⟩,hw⟩)
  · exact mem_union_right _ (mem_symmDiff.mpr (.inl ⟨hu,ht⟩))

end
end TotalColoring.Host.Parts
