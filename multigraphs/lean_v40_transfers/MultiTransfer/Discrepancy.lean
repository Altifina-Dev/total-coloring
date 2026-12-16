import MultiTransfer.Insert
import MultiStep.Free
import TotalColoring.FlowSigned

/-! Discrepancy on a pair of sides is the number of free vertices
on the second side minus that on the first. Its change is supported
on the transfer terminals. The cancellation follows FlowSigned,
now using stars in a graph with edge names. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [DecidableEq V]
    (G : Graph V E) (A B : Finset V)

def discrepancy (G : Graph V E) (U : Finset E) (A B : Finset V) : ℝ :=
  hits G U A - hits G U B - ((A.card : ℝ) - B.card)

theorem discrepancy_signed (U : Finset E) :
    discrepancy G U A B =
      ∑ v, if ¬(G.star U v).Nonempty then sign A B v else 0 := by
  have side (Y : Finset V) :
      (∑ x, if ¬(G.star U x).Nonempty then (if x ∈ Y then (1:ℝ) else 0) else 0) =
        (Y.card : ℝ) - hits G U Y := by
    have eq : (univ.filter fun v => ¬(G.star U v).Nonempty).filter
        (fun x => x ∈ Y) = Y.filter (fun v => ¬(G.star U v).Nonempty) := by
      ext x
      simp [and_comm]
    rw [← sum_filter, ← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one, hits,
      eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, card_filter_add_card_filter_not]
  have dist (p : Prop) [Decidable p] (a b : ℝ) :
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    split <;> simp
  simp only [sign, dist, sum_sub_distrib, side, discrepancy]
  ring

variable [Fintype C] [DecidableEq E] {G} {M : C → Finset V} {n : ℕ}
    {S : Finset V} {near : V → V → Prop} {U added : C → Finset E}
    {x : Index M → Pick V n}
    (data : SwitchData G U (used x) added)
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (old : ∀ i, (∑ v ∈ (track x i).toFinset,
      if ¬(G.star (U i.1) v).Nonempty then sign A B v else 0) =
        if (x i).2.isSome then 0 else sign A B (x i).1)
    (fresh : ∀ i, (∑ v ∈ (track x i).toFinset,
      if ¬(G.star (added i.1) v).Nonempty then sign A B v else 0) =
        if (x i).2.isSome then sign A B (x i).1 else 0)

include data safe old fresh

local notation "W" => switched G U (used x) added

theorem SwitchData.change (c : C) :
    discrepancy G ((W) c) A B - discrepancy G (U c) A B =
      ∑ i ∈ terminals x (A ∪ B) c, if (x i).2.isSome then sign A B (x i).1
        else -sign A B (x i).1 := by
  let J := univ.filter fun i : Index M => i.1 = c
  let T (i : Index M) := (track x i).toFinset
  let f (v : V) := (if ¬(G.star ((W) c) v).Nonempty then sign A B v else 0) -
    (if ¬(G.star (U c) v).Nonempty then sign A B v else 0)
  let g (i : Index M) := if (x i).2.isSome then sign A B (x i).1 else -sign A B (x i).1
  have dis : (J : Set (Index M)).PairwiseDisjoint T := by
    intro i hi j hj ne
    have col : i.1 = j.1 := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact disjoint_left.mpr fun _ left right => ne
      (same_track safe col (List.mem_toFinset.mp left) (List.mem_toFinset.mp right))
  rw [discrepancy_signed, discrepancy_signed, ← sum_sub_distrib]
  calc
    _ = ∑ v ∈ J.biUnion T, f v := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro v _ out
      have unseen : v ∉ used x c := by
        intro hv
        obtain ⟨i, col, seen⟩ := (mem_used x c v).mp hv
        exact out (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, col⟩, List.mem_toFinset.mpr seen⟩)
      simp only [f, data.outside unseen, sub_self]
    _ = ∑ i ∈ J, ∑ v ∈ T i, f v := sum_biUnion dis
    _ = ∑ i ∈ J, g i := by
      refine sum_congr rfl fun i hi => ?_
      have col : i.1 = c := (mem_filter.mp hi).2
      have before := old i
      have after := fresh i
      rw [col] at before after
      have eq : ∑ v ∈ T i, (if ¬(G.star ((W) c) v).Nonempty then sign A B v else 0) =
          if (x i).2.isSome then sign A B (x i).1 else 0 := by
        refine Eq.trans (sum_congr rfl ?_) after
        intro v hv
        rw [data.inside ((mem_used x c v).mpr ⟨i,col,List.mem_toFinset.mp hv⟩)]
      unfold f
      rw [sum_sub_distrib, eq, before]
      by_cases long : (x i).2.isSome <;> simp [g, long]
    _ = _ := by
      have sub : terminals x (A ∪ B) c ⊆ J := fun i hi =>
        mem_filter.mpr ⟨mem_univ _, ((mem_terminals _ _ _ i).mp hi).1⟩
      symm
      refine sum_subset sub ?_
      intro i hi out
      have miss : (x i).1 ∉ A ∪ B := fun hit => out
        ((mem_terminals _ _ _ i).mpr ⟨(mem_filter.mp hi).2, hit⟩)
      simp [sign_outside A B _ miss]

theorem SwitchData.cost (c : C) :
    |discrepancy G ((W) c) A B - discrepancy G (U c) A B| ≤
      ((terminals x (A ∪ B) c).card : ℝ) := by
  rw [data.change A B safe old fresh c]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _i ∈ terminals x (A ∪ B) c, (1 : ℝ)) ?_ (by simp)
  refine sum_le_sum fun i _ => ?_
  split
  · exact sign_small A B _
  rw [abs_neg]
  exact sign_small A B _

end
end MultiTotal.Walk
