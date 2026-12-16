import MultiDistribution.Cells

/-! Each high vertex on the other side of a cut from its home group
contributes a disjoint set of crossing names. This bounds the number
of vertices that must change sides when the cells are made whole. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical
noncomputable section

variable {V E I C : Type} {G : Graph V E} {P : Layer G I} {Q : Copies P C}
  [DecidableEq V] [Fintype I] (Z : Cells Q)

def Cells.exceptional (J : Finset I) (X : Finset V) :=
  ((X ∩ Z.allHigh) \ Z.high J) ∪ (Z.high J \ X)

theorem Cells.near (J : Finset I) (X : Finset V) :
    ((reps P J ∪ X) \ (Z.U J ∪ Z.Y X)) ∪ ((Z.U J ∪ Z.Y X) \ (reps P J ∪ X)) ⊆
      Z.exceptional J X := by
  intro x hx
  simp only [Cells.U,Cells.Y,Cells.exceptional,Cells.allHigh,mem_union,mem_sdiff,mem_inter] at hx ⊢
  grind

theorem Cells.near_all (J : Finset I) (X : Finset V) :
    ((reps P J ∪ X) \ Z.U J) ∪ (Z.U J \ (reps P J ∪ X)) ⊆ Z.exceptional J X ∪ Z.Y X := by
  intro x hx
  simp only [Cells.U,Cells.Y,Cells.exceptional,Cells.allHigh,mem_union,mem_sdiff,mem_inter] at hx ⊢
  grind

theorem Cells.exceptional_high (J : Finset I) (X : Finset V) :
    Z.exceptional J X ⊆ Z.allHigh := by
  intro x hx
  rcases mem_union.mp hx with a | b
  · exact (mem_inter.mp (mem_sdiff.mp a).1).2
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_sdiff.mp b).1
  exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

variable [Fintype E] [DecidableEq E]

theorem Cells.exceptional_sub (h : Z.Valid) (J : Finset I) (X : Finset V) (sub : X ⊆ P.M) :
    Z.exceptional J X ⊆ P.M := by
  intro x hx
  rcases mem_union.mp hx with a | b
  · exact sub (mem_inter.mp (mem_sdiff.mp a).1).1
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_sdiff.mp b).1
  exact h.regular i hi

theorem Cells.home_disjoint (h : Z.Valid) (base : P.Base) :
    (Z.allHigh : Set V).PairwiseDisjoint Z.home := by
  intro x hx y hy ne
  obtain ⟨i,_,ix⟩ := mem_biUnion.mp (show x ∈ Z.allHigh from hx)
  obtain ⟨j,_,jy⟩ := mem_biUnion.mp (show y ∈ Z.allHigh from hy)
  refine disjoint_left.mpr ?_
  intro e ex ey
  obtain ⟨star,other⟩ := h.home_edges i x ix e ex
  have xi := (G.mem_star.mp star).2
  have yi := (G.mem_star.mp (h.home_edges j y jy e ey).1).2
  have eq : G.other x e = y := by
    obtain ⟨diff,inc⟩ := G.other_spec xi
    grind [Graph.Inc]
  exact (base.groups.regular y).mp (h.regular j jy) i (eq ▸ other)

theorem Cells.home_cross (h : Z.Valid) (base : P.Base)
    (J : Finset I) (X : Finset V) (sub : X ⊆ P.M) {x : V} (hx : x ∈ Z.exceptional J X) :
    Z.home x ⊆ G.boundary (reps P J ∪ X) ∩ Q.H := by
  obtain ⟨i,_,ix⟩ := mem_biUnion.mp (Z.exceptional_high J X hx)
  intro e he
  obtain ⟨star,other⟩ := h.home_edges i x ix e he
  obtain ⟨eh,inc⟩ := G.mem_star.mp star
  refine mem_inter.mpr ⟨?_,eh⟩
  have out : x ∉ reps P J := by
    intro hit
    obtain ⟨j,_,jx⟩ := mem_biUnion.mp hit
    exact (base.groups.regular x).mp (h.regular i ix) j jx
  have off : G.other x e ∉ X :=
    fun m => (base.groups.regular _).mp (sub m) i other
  have home : G.other x e ∈ reps P J ↔ x ∈ Z.high J := by
    constructor
    · intro hit
      obtain ⟨j,hj,bj⟩ := mem_biUnion.mp hit
      exact mem_biUnion.mpr ⟨i,base.groups.unique j i _ bj other ▸ hj,ix⟩
    · intro hit
      obtain ⟨j,hj,wj⟩ := mem_biUnion.mp hit
      exact mem_biUnion.mpr ⟨i,h.unique j i _ wj ix ▸ hj,other⟩
  have diff : ¬ (x ∈ reps P J ∪ X ↔ G.other x e ∈ reps P J ∪ X) := by
    simp only [Cells.exceptional,mem_union,mem_inter,mem_sdiff] at hx
    simp only [mem_union,home]
    grind
  have oi := (G.other_spec inc).2
  simp only [Graph.boundary,mem_filter,mem_univ,true_and]
  grind [Graph.Inc]

theorem Cells.exceptional_bound (h : Z.Valid) (base : P.Base)
    (J : Finset I) (X : Finset V) (sub : X ⊆ P.M)
    (cheap : cut G Q.H (reps P J ∪ X) / P.k ≤ 1.02) :
    (Z.exceptional J X).card ≤ 6 * P.μ := by
  let T := Z.exceptional J X
  have dis : (T : Set V).PairwiseDisjoint Z.home := by
    intro x hx y hy ne
    exact Z.home_disjoint h base (Z.exceptional_high J X hx) (Z.exceptional_high J X hy) ne
  have cross : T.biUnion Z.home ⊆ G.boundary (reps P J ∪ X) ∩ Q.H := by
    intro e he
    obtain ⟨x,hx,ex⟩ := mem_biUnion.mp he
    exact Z.home_cross h base J X sub hx ex
  have total : (T.card:ℝ) * (7 * P.k) ≤ 40 * P.μ * cut G Q.H (reps P J ∪ X) := by
    calc
      _ = ∑ _x ∈ T, (7:ℝ) * P.k := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, (40:ℝ) * P.μ * (Z.home x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i,_,ix⟩ := mem_biUnion.mp (Z.exceptional_high J X hx)
        exact h.many i x ix
      _ = 40 * (P.μ:ℝ) * (T.biUnion Z.home).card := by rw [card_biUnion dis,Nat.cast_sum,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card cross)) (by positivity)
  have kp := Nat.cast_pos (α := ℝ) |>.mpr base.kp
  have cap := mul_le_mul_of_nonneg_left ((div_le_iff₀ kp).mp cheap) (Nat.cast_nonneg P.μ)
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) P.μ) kp.le
  have result : (T.card:ℝ) ≤ 6 * P.μ := by
    apply (mul_le_mul_iff_left₀ kp).mp
    linarith only [cap,total,nn]
  exact_mod_cast result

end
end MultiTotal.Distribution.Layer
