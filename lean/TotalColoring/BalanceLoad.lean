import TotalColoring.BalancePhysical
import TotalColoring.BalanceGrouping

/-! Each ordered original boundary incidence receives at most one
early color. Recoloring a cover of the stripped graph preserves the
sum of the counts on each original paired part. -/

namespace TotalColoring.Host.Parts.Classes

open Finset Round
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L γ s : ℝ} {d r : ℕ} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (h : P.Classes G R Q T J γ s)

include h

theorem boundary_le_load (i : I) :
    (∑ c, P.boundaryCount G (J c) i) ≤ (P.load G i : ℝ) := by
  unfold boundaryCount load
  rw [sum_comm, Nat.cast_sum]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  calc
    _ ≤ ∑ y : V, if (P.keep G).Adj x y then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro y _
      rw [sum_boole]
      by_cases e : (P.keep G).Adj x y
      · rw [ite_eq_left e]
        have one : (univ.filter fun c => (J c).Adj (.inl x) (.inl y)).card ≤ 1 := by
          apply card_le_one.mpr
          intro c hc b hb
          exact by_contra fun ne => SimpleGraph.disjoint_left.mp (h.sep ne) _ _
            (mem_filter.mp hc).2 (mem_filter.mp hb).2
        exact_mod_cast one
      · have empty : (univ.filter fun c => (J c).Adj (.inl x) (.inl y)) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro c hc
          apply e
          exact (P.original_adj G R x y).mp
            (h.strip_host c ((P.strip_original G _ x y).mpr (mem_filter.mp hc).2))
        rw [ite_eq_right e, empty, card_empty, Nat.cast_zero]
    _ = _ := by
      have eq : univ.filter ((P.keep G).Adj x) = (P.keep G).neighborFinset x := by
        ext y
        simp
      rw [sum_boole, eq, SimpleGraph.card_neighborFinset_eq_degree]

variable {C : Type} [Fintype C]
    (B : Oriented.System.Classes (selected (fun c => P.strip G L d (J c))) C)

theorem count_eq_boundary (full : B.covers) (i : I) (paired : P.opposite i ≠ i) :
    (∑ c, B.count c (P.originalPart G L d i)) = ∑ c, P.boundaryCount G (J c) i := by
  rw [B.count_of_cover full, ← h.physical.count_of_cover h.physical_covers]
  exact sum_congr rfl fun c _ => h.physical_count c i paired

theorem count_le_load (full : B.covers) (i : I) (paired : P.opposite i ≠ i) :
    (∑ c, B.count c (P.originalPart G L d i)) ≤ (P.load G i : ℝ) :=
  (h.count_eq_boundary B full i paired).trans_le (h.boundary_le_load i)

end TotalColoring.Host.Parts.Classes
