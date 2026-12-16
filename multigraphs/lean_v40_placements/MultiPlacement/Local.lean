import MultiPlacement.Plan
import MultiContacts.Branch

/-! Local plans retaining the two original sides. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E I U F : Type} [Fintype E] {G : Graph V E} {P : Parts I V}
    {d p : ℕ} {θ η γ θ₂ : ℝ} {small : I → Prop}
    (M : Graph U F) (D : Finset F) (v : V ↪ U)

variable [Fintype F] [Fintype U] [DecidableEq V] [DecidableEq F]

theorem local_plan (sc : Attach.Scale p d θ₂ γ η) (geo : G.SmallBounds P small d θ η) (size : 2*θ*d ≤ (p:ℝ)/200)
    (i : I) (sm : small i)
    (raw : ∀ x ∈ P.part i ∪ P.part (P.opposite i),
      (M.star D (v x)).card ≤ (G.star (G.keptEdges P) x).card)
    (ordinary : P.opposite i = i → M.inside ((P.part i).map v) ∩ D = ∅)
    (paired : P.opposite i ≠ i → ((((P.part i).card:ℤ)-(P.part (P.opposite i)).card).natAbs:ℝ) ≤ 2*η*d ∧
      100 * |signedLate p (incidences M D ((P.part i).map v)) (incidences M D ((P.part (P.opposite i)).map v)) (((P.part i).card:ℤ)-(P.part (P.opposite i)).card)| ≤ p) :
    LocalPlan (M.spanning D) ((P.part i ∪ P.part (P.opposite i)).map v)
      ((P.part i).map v) ((P.part (P.opposite i)).map v) (P.opposite i ≠ i)
      (((P.part i).card:ℤ)-(P.part (P.opposite i)).card) p θ₂ (Side.limit d γ η) := by
  have tiny : θ₂ ≤ 1/100 := by linarith only [sc.small]
  obtain ⟨le,cap⟩ := Contacts.part_limit M D v geo size i sm
    (fun x hx => raw x (mem_union_left _ hx))
  by_cases fixed : P.opposite i = i
  · have mass : (incidences M D ((P.part i).map v):ℝ) ≤ 2*η*d^2 := by
      linarith only [le,Nat.cast_nonneg (α := ℝ) (incidences M D ((P.part i).map v))]
    have zero : ((0:ℕ):ℝ) ≤ 2*η*d := by
      rw [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.en) (Nat.cast_nonneg _)
    rw [show (P.opposite i ≠ i) = False from eq_false (not_not.mpr fixed),fixed,union_idempotent]
    refine ordinary_plan _ ?_ sc.even sc.pos tiny ?_ ?_ ?_
    · apply card_eq_zero.mp
      rw [M.spanning_inside,ordinary fixed,card_empty]
    · rw [Attach.spanning_sum]
      exact Replacement.count_size sc mass zero
    · intro x hx
      rw [M.spanning_deg]
      exact cap x hx
    · rw [Attach.spanning_sum]
      exact Replacement.count_bound sc mass zero
  obtain ⟨more,other⟩ := Contacts.part_limit M D v geo size _ (geo.paired i sm)
    (fun x hx => raw x (mem_union_right _ hx))
  obtain ⟨gap,signed⟩ := paired fixed
  have mass : ((incidences M D ((P.part i).map v) +
      incidences M D ((P.part (P.opposite i)).map v) : ℕ):ℝ) ≤ 2*η*d^2 := by
    rw [Nat.cast_add]
    linarith only [le,more]
  rw [map_union,show (P.opposite i ≠ i) = True from eq_true fixed]
  refine paired_plan _ ((disjoint_map _).mpr (P.disjoint _ _ (Ne.symm fixed)))
    sc.even sc.pos tiny ?_ ?_ ?_ ?_
  · rw [Attach.spanning_sum,Attach.spanning_sum]
    exact Replacement.count_size sc mass gap
  · intro y hy
    rw [M.spanning_deg]
    exact (mem_union.mp hy).elim (cap y) (other y)
  · rw [Attach.spanning_sum,Attach.spanning_sum]
    exact signed
  · rw [Attach.spanning_sum,Attach.spanning_sum]
    exact Replacement.count_bound sc mass gap

end
end MultiTotal.Placement
