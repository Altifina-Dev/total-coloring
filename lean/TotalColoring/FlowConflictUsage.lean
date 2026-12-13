import TotalColoring.FlowConflictMass
import TotalColoring.FlowConflictRelation

/-! Sum the visit and jump estimates over the vertices and edges
of one transfer. Counting both orientations of a jump as one
possible shared edge preserves the insertion bound. -/

namespace TotalColoring.Flow.Table

open Finset StoppedWalk
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] {S : C → Finset V}
    {n : ℕ} (U : Table S n) {visit ins : ℝ} (hn : 0 < n)

theorem visit_mass (visits : ∀ c v, (∑ x ∈ S c, ∑ a : Pick V n,
      if v ∈ Pick.tail a then weight U.direct U.long c x a else 0) ≤ visit)
    (c : C) (v : V) :
    U.hitMass (fun j b => c = j.1 ∧ v ∈ Pick.tail b) ≤ visit := by
  rw [U.hitMass_eq (fun e _ b => c = e ∧ v ∈ Pick.tail b), sum_eq_single c]
  · simpa only [true_and] using visits c v
  · intro e _ ne
    simp [ne.symm]
  · simp

include hn

theorem meet_mass (vn : 0 ≤ visit) (visits : ∀ c v, (∑ x ∈ S c, ∑ a : Pick V n,
      if v ∈ Pick.tail a then weight U.direct U.long c x a else 0) ≤ visit)
    (i : Index S) (a : Pick V n) :
    U.hitMass (fun j b => i.1 = j.1 ∧ ∃ v ∈ Pick.tail a, v ∈ Pick.tail b) ≤
      2 * n * visit := by
  have size := (List.toFinset_card_le (Pick.tail a)).trans (Pick.tail_length hn a)
  have le : ((Pick.tail a).toFinset.card : ℝ) ≤ 2 * n := by exact_mod_cast size
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le vn)
  refine U.hitMass_cover _ (Pick.tail a).toFinset
    (fun v j b => i.1 = j.1 ∧ v ∈ Pick.tail b) ?_ (fun v _ => U.visit_mass visits i.1 v)
  rintro _ _ _ ⟨eq, v, left, right⟩
  exact ⟨v, List.mem_toFinset.mpr left, eq, right⟩

theorem jump_mass (jn : 0 ≤ ins) (jumps : ∀ u v, (∑ c, ∑ x ∈ S c, ∑ a : Pick V n,
      if ∃ edge ∈ Pick.jumps x a, sameEdge u v edge.1 edge.2 then
        weight U.direct U.long c x a else 0) ≤ ins)
    (i : Index S) (a : Pick V n) :
    U.hitMass (fun j b => ∃ e ∈ Pick.jumps i.2.val a,
      ∃ f ∈ Pick.jumps j.2.val b, sameEdge e.1 e.2 f.1 f.2) ≤ n * ins := by
  have size := Pick.jumps_card hn i.2.val a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) jn)
  refine U.hitMass_cover _ (Pick.jumps i.2.val a)
    (fun e j b => ∃ f ∈ Pick.jumps j.2.val b, sameEdge e.1 e.2 f.1 f.2)
    (fun _ _ _ hit => hit) ?_
  intro e _
  rw [U.hitMass_eq (fun _ x b => ∃ f ∈ Pick.jumps x b, sameEdge e.1 e.2 f.1 f.2)]
  refine le_trans (le_of_eq ?_) (jumps e.1 e.2)
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
  by_cases hit : ∃ f ∈ Pick.jumps x b, sameEdge e.1 e.2 f.1 f.2 <;> simp [hit]

end TotalColoring.Flow.Table
