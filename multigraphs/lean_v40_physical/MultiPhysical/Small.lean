import MultiPhysical.Paired
import MultiPhysical.Private
import MultiPhysical.Start
import MultiExpand.Cores

/-! Ungrouped bipartite cores retain the exact two boundary counts.
The private pairs avoid both original shores, so those counts give
the initial coverage and the signed estimate. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ δ η b : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    {X : Finset (Finset (B.Point (C.Aux G N d)))} {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N δ η b M D F)

local notation "L" => original B (C.Aux G N d)
local notation "K" => ground C G Q
local notation "Y" => coloring h.family K

theorem original_regular (i : C.K) : L i.val ⊆ R.plan.X ∪ R.plan.W := by
  intro x hx
  simpa only [Setup.regularSet,mem_union] using (R.regular_iff x).mpr (original_ix B _ i hx)

theorem ungrouped_private (i j : C.K) :
    GroupBalance.Across (unionGraph h.family K) (L i.val) (L j.val) (surviving M D K) := by
  refine private_across h.family K _ _ ?_
  intro c x y xy
  have off (z : B.Point (C.Aux G N d)) (hz : x = z ∨ y = z) (k : C.K) : z ∉ L k.val := by
    intro mem
    have eq := Iteration.pairStar_regular (T := R.frame) (h.family.pairs c) z
      (original_regular R k mem)
    have hit : (x,y) ∈ Iteration.pairStar (D c) z := mem_filter.mpr ⟨xy,hz⟩
    rw [eq] at hit
    exact (notMem_empty _ hit).elim
  exact ⟨iff_of_false (off x (.inl rfl) i) (off y (.inr rfl) j),
    iff_of_false (off y (.inr rfl) i) (off x (.inl rfl) j)⟩

set_option maxHeartbeats 1500000 in
theorem coverage_eq (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : C.K) (pair : C.pads.opposite i ≠ i) :
    (∑ c, ((Y).coverage (L i.val) c : ℝ)) = Accounting.boundaryHits C G Q M i := by
  rw [boundary_hits B Q reg M i,← total_mask h.family K (base C G Q) (L i.val)]
  refine sum_congr rfl fun c _ => congrArg Nat.cast ?_
  exact coverage_mask h.family K _ (original_regular R i) _
    (fun e he x hx inc => paired_base B Q reg pads i pair x hx e he inc) c

theorem coverage_le (dp : 0 < d) (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : C.K) (pair : C.pads.opposite i ≠ i) :
    (∑ c, ((Y).coverage (L i.val) c : ℝ)) ≤ Inputs.weight C G d i * (d:ℝ)^2 := by
  rw [coverage_eq R h pads i pair]
  exact boundary_le C G Q M h.family.disjoint dp i

set_option maxHeartbeats 2200000 in
theorem small_pair (boundary : Accounting.Boundary C G Q M δ η) (dp : 0 < d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (P₀ : PairedParts (B.Point (C.Aux G N d))) (pair : Pairs B (C.Aux G N d) P₀)
    (small : ∀ i, Inputs.weight C G d i ≤ η) (i : Rep C) :
    Expand.Bipartite (unionGraph h.family K) (fun x : ↥(vertices C G N d) => B.project x.val)
      (surviving M D K) Y P₀ (A C G N d (.inr i)) (Physical.B C G N d (.inr i))
        false δ η b d := by
  let j := C.pads.opposite i.val
  have ne : j ≠ i.val := fun eq => i.paired (congrArg Subtype.val eq)
  have opp : C.pads.opposite j ≠ j := fun eq => ne (C.pads.inv.injective eq)
  obtain ⟨mem,mate⟩ := pair.ungrouped i.val i.paired
  have right := (pair.ungrouped j (fun eq => opp (Subtype.ext eq))).1
  refine ⟨L i.val.val,L j.val,?_,?_,?_,mem,mate,ungrouped_private R h i.val j,
    original_disjoint B _ i.val j ne.symm,?_⟩
  · intro x
    exact (mem_A C G N d (.inr i) x).trans (mem_original B _ i.val x.val).symm
  · intro x
    exact (mem_B C G N d (.inr i) x).trans (mem_original B _ j x.val).symm
  · rw [A,Physical.B,card_map,card_map,original_card B _ i.val,original_card B _ j]
    rfl
  · refine ⟨?_,right,(coverage_le R h dp pads i.val ne).trans
      (mul_le_mul_of_nonneg_right (small _) (sq_nonneg _)),
      (coverage_le R h dp pads j opp).trans (mul_le_mul_of_nonneg_right (small _) (sq_nonneg _))⟩
    simp only [GroupBalance.score,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,coverage_eq R h pads i.val ne,coverage_eq R h pads j opp,
      original_card B _ i.val,original_card B _ j]
    rw [← mul_sub]
    exact boundary.signed i.val ne

end
end MultiTotal.Physical
