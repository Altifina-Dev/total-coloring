import MultiReplacement.ReadyModel
import MultiReplacement.ReadySize

/-! Local readiness from incidence tests on the surviving names.
Actual cut estimates enter later in the proof for the assembled graph. -/

namespace MultiTotal.Replacement

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (D : Finset E)
    {p d : ℕ} {θ γ η : ℝ} {S : Finset V}

inductive Branch (S : Finset V) (p d : ℕ) (η : ℝ) : Prop where
  | ordinary (empty : G.inside S ∩ D = ∅)
      (mass : (incidences G D S:ℝ) ≤ 2*η*d^2)
      (cap : ∀ x ∈ S, ((G.star D x).card:ℝ) ≤ p/200)
  | paired (A B : Finset V) (s : ℤ) (eq : S = A ∪ B) (dis : Disjoint A B)
      (mass : ((incidences G D A + incidences G D B : ℕ):ℝ) ≤ 2*η*d^2)
      (size : (s.natAbs:ℝ) ≤ 2*η*d)
      (cap : ∀ x ∈ S, ((G.star D x).card:ℝ) ≤ p/200)
      (signed : 100 * |signedLate p (incidences G D A) (incidences G D B) s| ≤ p)

variable {G D}

theorem Branch.ready (h : Branch G D S p d η) (sc : Attach.Scale p d θ γ η) :
    Ready (G.spanning D) S p θ := by
  have tiny : θ ≤ 1/100 := by linarith only [sc.small]
  cases h with
  | ordinary empty mass cap =>
    refine ready_ordinary _ ?_ sc.even sc.pos tiny ?_ ?_
    · apply card_eq_zero.mp
      rw [G.spanning_inside,empty,card_empty]
    · rw [Attach.spanning_sum]
      exact count_size sc mass (by
        rw [Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) sc.en) (Nat.cast_nonneg _))
    · intro v hv
      rw [G.spanning_deg]
      exact cap v hv
  | paired A B s eq dis mass size cap signed =>
    subst S
    refine ready_paired _ (s := s) dis sc.even sc.pos tiny ?_ ?_ ?_
    · rw [Attach.spanning_sum,Attach.spanning_sum]
      exact count_size sc mass size
    · intro v hv
      rw [G.spanning_deg]
      exact cap v hv
    · rw [Attach.spanning_sum,Attach.spanning_sum]
      exact signed

end
end MultiTotal.Replacement
