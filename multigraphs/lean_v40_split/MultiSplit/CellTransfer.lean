import MultiSplit.Cell
import MultiSplit.Plan

/-!
# Recovering the cell counts after the reserved edges are chosen

For a nonempty test on reserved edges it suffices to control the
number chosen at a high vertex or the number chosen at one pair of
endpoints. The counts add over disjoint edge sets.
-/

namespace MultiTotal.Division.Plan

open Finset Factor
open scoped Classical

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)

theorem count_add [DecidableEq E] {D C : Finset E} (dis : Disjoint D C) (q : CellTest V J) :
    P.count (D ∪ C) q = P.count D q + P.count C q := by
  rw [count,count,count,filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))

theorem reserved_counts {C B : Finset E} {t a : ℝ} (an : 0 ≤ a)
    (sub : C ⊆ B) (saved : B ⊆ P.R)
    (source : ∀ i, |((row P.u C i).card:ℝ) - t * (row P.u B i).card| ≤ a)
    (pairs : ∀ i j, |((row P.v (row P.u C i) j).card:ℝ) -
      t * (row P.v (row P.u B i) j).card| ≤ 1 + a) :
    ∀ q, |(P.count C q:ℝ) - t * P.count B q| ≤ 1 + a := by
  intro q
  let w := cellWeight G P.X P.W P.cell P.side P.realEdge q
  have eq (S) : (P.count S q:ℝ) = ∑ e ∈ S, w e :=
    (cell_count G P.X P.W P.cell P.side P.realEdge S q).symm
  have trace (D : E → Prop) [DecidablePred D]
      (weight : ∀ e ∈ P.R, w e = if D e then 1 else 0)
      (S : Finset E) (hs : S ⊆ P.R) : (P.count S q:ℝ) = ((S.filter D).card:ℝ) := by
    rw [eq,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun e he => ?_
    rw [weight e (hs he)]
    split <;> simp
  rcases cell_reserve G P.X P.W P.cell P.side P.realEdge P.R P.u P.v P.reserve q with
    off | ⟨i,_,one⟩ | ⟨i,_,j,two⟩
  · have zero (S : Finset E) (hs : S ⊆ P.R) : (P.count S q:ℝ) = 0 :=
      (eq S).trans (sum_eq_zero fun e he => off e (hs he))
    rw [zero C (sub.trans saved),zero B saved,mul_zero,sub_zero,abs_zero]
    linarith
  · have same := trace (fun e => P.u e = i) one
    rw [same C (sub.trans saved),same B saved]
    exact (source i).trans (le_add_of_nonneg_left zero_le_one)
  · have same (S : Finset E) (hs : S ⊆ P.R) :
        (P.count S q:ℝ) = ((row P.v (row P.u S i) j).card:ℝ) := by
      rw [trace (fun e => (P.u e,P.v e) = (i,j)) two S hs,row,row,filter_filter]
      simp only [Prod.mk.injEq]
    rw [same C (sub.trans saved),same B saved]
    exact pairs i j

end MultiTotal.Division.Plan
