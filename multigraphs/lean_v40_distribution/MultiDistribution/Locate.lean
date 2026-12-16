import MultiDistribution.Cells
import MultiDistribution.Law
import Mathlib.Algebra.BigOperators.Field

/-! Write a possible obstruction as the union of complete sets of
representatives and a set of exterior vertices. Compute its total
miss exactly in terms of the expanded sizes of the grouped cores. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical
noncomputable section

variable {V E I C : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {G : Graph V E} {P : Layer G I} {Q : Copies P C}

def volume (P : Layer G I) (J : Finset I) : ℝ := ((∑ i ∈ J, P.size i:ℕ):ℝ) / P.D

structure Located (Q : Copies P C) (J : Finset I) (X : Finset V) : Prop where
  group : J.Nonempty
  regular : X ⊆ P.M
  outside : Disjoint X Q.pad
  odd : Odd (P.reps J ∪ X).card
  copy : ∀ x ∈ P.reps J ∪ X, ∀ y ∈ P.reps J ∪ X, Q.tag x = Q.tag y
  cheap : P.r * cut G Q.H (P.reps J ∪ X) + 1.25 * P.volume J + (X.card:ℝ)/P.n < 1

theorem Base.disjoint (base : P.Base) (J : Finset I) : Disjoint (P.reps J) P.M := by
  rw [disjoint_left]
  intro x hx mem
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact (base.groups.regular x).mp mem i hi

theorem Base.pairwise (base : P.Base) (J : Finset I) :
    (J : Set I).PairwiseDisjoint P.B := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun x hx hy => ne (base.groups.unique i j x hx hy)

theorem Base.reps_miss (base : P.Base) {m : V → ℝ} (hm : P.LawMiss m) (J : Finset I) :
    ∑ x ∈ P.reps J, m x = 1.25 * P.volume J := by
  rw [reps,sum_biUnion (base.pairwise J)]
  have eq (i) : ∑ x ∈ P.B i, m x = P.mass i := hm.mass i
  simp only [eq,mass,volume,Nat.cast_sum,mul_sum,← mul_div_assoc,sum_div]

theorem Obstruction.locate [Fintype I] (base : P.Base) {m : V → ℝ} (hm : P.LawMiss m)
    {S : Finset V} (h : Obstruction Q m S) :
    ∃ J X, Located Q J X := by
  let J := univ.filter fun i => P.B i ⊆ S
  let X := S ∩ P.M
  have reg : X ⊆ P.M := inter_subset_right
  have eq : P.reps J ∪ X = S := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hit | mem
      · obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hit
        exact (mem_filter.mp hi).2 xi
      exact (mem_inter.mp mem).1
    · intro hx
      by_cases reg : x ∈ P.M
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,reg⟩)
      have ex : ∃ i, x ∈ P.B i := by
        by_contra! no
        exact reg ((base.groups.regular x).mpr no)
      obtain ⟨i,hi⟩ := ex
      have sub := h.whole i ⟨x,mem_inter.mpr ⟨hi,hx⟩⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,sub⟩,hi⟩)
  have miss := sum_union (f := m) ((base.disjoint J).mono_right reg)
  rw [eq,base.reps_miss hm,regular_miss (P := P) hm reg] at miss
  refine ⟨J,X,?_,reg,h.outside.mono_left inter_subset_left,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := h.grouped
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · rw [eq]
    exact h.odd
  · rw [eq]
    exact h.copy
  · rw [eq,add_assoc,← miss]
    exact h.cheap

end
end MultiTotal.Distribution.Layer
