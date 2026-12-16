import MultiSide.Layout
import MultiDivision.Signed

/-!
# Support counts on the original retained names

The two parts of a paired core have identical retained edge sets.
On an ordinary core each retained edge contributes two incidences.
-/

namespace MultiTotal.Slots

open Finset Graph TotalColoring.Host
open scoped Classical

variable {V E I C : Type} [Fintype E] [Fintype C] {d : ℕ}
    (G : Graph V E) (P : Parts I V) (A : (G.spanning (G.keptEdges P)).Painting C)
    (reg : ∀ x, G.deg x = d) (card : Fintype.card C = d+2)

omit [Fintype C] in
private theorem kept_total (i : I) :
    (∑ x ∈ P.part i, (G.spanning (G.keptEdges P)).deg x) = G.partLoad P i :=
  sum_congr rfl fun x _ => G.spanning_deg _ x

include reg card

theorem signed_total (i : I) :
    (∑ c, A.offset (P.part i) (P.part (P.opposite i)) (Stage.difference P i) c) =
      -2 * Stage.difference P i := by
  have diff : (G.partLoad P i : ℤ) - G.partLoad P (P.opposite i) =
      (d:ℤ) * Stage.difference P i := by
    by_cases same : P.opposite i = i
    · simp [Stage.difference,same]
    apply Int.cast_injective (α := ℝ)
    simp only [Stage.difference,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    exact Stage.paired_diff G P reg same
  rw [A.offset_total _ _ _ (kept_total G P i) (kept_total G P (P.opposite i)),
    Group.signedLate,card,diff,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem ordinary_total [DecidableEq C] (i : I) (fixed : P.opposite i = i)
    (f : V → C) (free : ∀ x ∈ P.part i, ¬A.hit (f x) x) :
    (∑ c, ((P.part i).card - (A.coverage (P.part i) c +
      ((P.part i).filter fun x => f x = c).card))) =
        2 * (G.retainedPart P i).card + (P.part i).card := by
  have le (c : C) : A.coverage (P.part i) c +
      ((P.part i).filter fun x => f x = c).card ≤ (P.part i).card := by
    have dis : Disjoint ((P.part i).filter (A.hit c)) ((P.part i).filter fun x => f x = c) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨mem,rfl⟩ := mem_filter.mp hy
      exact free x mem (mem_filter.mp hx).2
    rw [Painting.coverage,← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have tally : (∑ c, ((P.part i).filter fun x => f x = c).card) = (P.part i).card := by
    simpa using sum_card_fiberwise_eq_card_filter (P.part i) univ f
  have eq := G.load_balance P reg i
  simp only [Parts.factor,fixed,ite_true] at eq
  rw [sum_tsub_distrib univ (fun c _ => le c),sum_const,card_univ,Nat.nsmul_eq_mul,
    card,sum_add_distrib,A.coverage_total,kept_total,tally,Nat.add_mul,Nat.mul_comm d]
  omega

end MultiTotal.Slots
