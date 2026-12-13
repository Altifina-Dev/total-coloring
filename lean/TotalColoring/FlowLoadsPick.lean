import TotalColoring.FlowMenu
import TotalColoring.FlowSimpleInsertTotal

/-! Section 7. A transfer outcome records all visited vertices
after the start, and all ordered jumps including the first one.
The latter set includes shortcut jumps, which is harmless for
an upper bound on the actual edges inserted. -/

namespace TotalColoring.Flow

open StoppedWalk Finset
open scoped Classical

variable {V C : Type} {n : ℕ}

namespace Pick

def tail (a : Pick V n) : List V :=
  match a.2 with
  | none => [a.1]
  | some r => vertices r.1.val r.2.1 a.1 r.2.2

theorem tail_length (hn : 0 < n) (a : Pick V n) : (tail a).length ≤ 2 * n := by
  obtain ⟨y, _ | r⟩ := a
  · simp only [tail, List.length_cons, List.length_nil]
    omega
  · simp only [tail, vertices_length]
    omega

variable [DecidableEq V]

def jumps (x : V) (a : Pick V n) : Finset (V × V) :=
  match a.2 with
  | none => {(x, a.1)}
  | some r => insert (x, r.2.1) (univ.image r.2.2)

theorem jumps_card (hn : 0 < n) (x : V) (a : Pick V n) : (jumps x a).card ≤ n := by
  obtain ⟨y, _ | r⟩ := a
  · exact (card_singleton _).trans_le hn
  · refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
    rw [card_univ, Fintype.card_fin]
    exact r.1.isLt

theorem edge_none (u v x y : V) :
    (∃ e ∈ jumps x ((y, none) : Pick V n), sameEdge u v e.1 e.2) ↔ sameEdge u v x y := by
  simp [jumps]

theorem edge_some (u v x y : V) (r : PairRoute V n) :
    (∃ e ∈ jumps x (y, some r), sameEdge u v e.1 e.2) ↔ pairInserts u v x r := by
  simp [jumps, pairInserts]

end Pick

namespace Table

variable [Fintype V] [DecidableEq V] {S : C → Finset V} (T : Table S n)

theorem visit_row (c : C) (x v : V) :
    (∑ a : Pick V n, if v ∈ Pick.tail a then weight T.direct T.long c x a else 0) =
      T.direct c x v + ∑ y, ∑ r : PairRoute V n,
        if v ∈ vertices r.1.val r.2.1 y r.2.2 then T.long c x y r else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Pick.tail, List.mem_singleton, weight, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true]
  refine congrArg (_ + ·) (sum_congr rfl fun y _ => sum_congr rfl fun r _ => ?_)
  by_cases hit : v ∈ vertices r.1.val r.2.1 y r.2.2 <;> simp [hit]

theorem insert_row (c : C) (x u v : V) :
    (∑ a : Pick V n, if ∃ e ∈ Pick.jumps x a, sameEdge u v e.1 e.2 then
      weight T.direct T.long c x a else 0) =
      (∑ y, if sameEdge u v x y then T.direct c x y else 0) +
      ∑ y, ∑ r : PairRoute V n, if pairInserts u v x r then T.long c x y r else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Pick.edge_none, Pick.edge_some, weight, sum_add_distrib]

theorem direct_charge (c : C) (u v : V) :
    (∑ x ∈ S c, ∑ y, if sameEdge u v x y then T.direct c x y else 0) ≤
      T.direct c u v + T.direct c v u := by
  let f (z w x y : V) := if x = z then if y = w then T.direct c x y else 0 else 0
  have full (z w : V) : ∑ x, ∑ y, f z w x y = T.direct c z w := by
    have row (x : V) : ∑ y, f z w x y = if x = z then T.direct c x w else 0 := by
      by_cases hit : x = z <;> simp [hit, f]
    simp [row]
  have nn (z w x y : V) : 0 ≤ f z w x y := by
    unfold f
    split_ifs <;> first | exact le_rfl | exact T.first _ _ _
  calc
    _ ≤ ∑ x ∈ S c, ∑ y, (f u v x y + f v u x y) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      split
      · next hit =>
        rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact le_add_of_le_of_nonneg (by simp [f]) (nn _ _ _ _)
        · exact le_add_of_nonneg_of_le (nn _ _ _ _) (by simp [f])
      · exact add_nonneg (nn _ _ _ _) (nn _ _ _ _)
    _ ≤ ∑ x, ∑ y, (f u v x y + f v u x y) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        sum_nonneg fun y _ => add_nonneg (nn _ _ x y) (nn _ _ x y)
    _ = _ := by simp only [sum_add_distrib, full]

end Table
end TotalColoring.Flow
