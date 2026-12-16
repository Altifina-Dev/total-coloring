import MultiFactors.Names

/-!
A wall can change only through changed names incident with a selected
cell. In a signed total an incidence has coefficient of absolute value
at most one. A common incidence budget controls the two changes.
-/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)
    {A B D : Finset E} [DecidableEq E]

private theorem filter_change (left : A \ B ⊆ D) (right : B \ A ⊆ D)
    (f : E → Prop) [DecidablePred f] :
    |((B.filter f).card : ℝ) - (A.filter f).card| ≤ (D.filter f).card := by
  have one (X Y : Finset E) (sub : X \ Y ⊆ D) :
      ((X.filter f).card : ℝ) ≤ (Y.filter f).card + (D.filter f).card := by
    rw [← Nat.cast_add,Nat.cast_le]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro e he
    obtain ⟨hit,good⟩ := mem_filter.mp he
    by_cases h : e ∈ Y
    · exact mem_union_left _ (mem_filter.mpr ⟨h,good⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨sub (mem_sdiff.mpr ⟨hit,h⟩),good⟩)
  exact abs_sub_le_iff.mpr ⟨by linarith only [one B A right],by linarith only [one A B left]⟩

private theorem wall_diff (left : A \ B ⊆ D) (right : B \ A ⊆ D) (I : Finset J) :
    |P.wall B I - P.wall A I| ≤ P.wall D I := by
  unfold Plan.wall
  exact filter_change left right _

omit [DecidableEq E] in
private theorem wall_hit (e : E) (I : Finset J)
    (he : e ∈ D.filter (fun f => P.realEdge f ∧
      ¬ ((∃ i ∈ I, P.cell (G.a f) = some i) ↔ (∃ i ∈ I, P.cell (G.b f) = some i)))) :
    e ∈ D ∧ ¬ ((∃ i ∈ I, P.cell (G.a e) = some i) ↔ (∃ i ∈ I, P.cell (G.b e) = some i)) := by
  obtain ⟨de,_,cross⟩ := mem_filter.mp he
  exact ⟨de,cross⟩

private theorem degree_diff (left : A \ B ⊆ D) (right : B \ A ⊆ D) (x : V) :
    |((G.star B x).card : ℝ) - (G.star A x).card| ≤ (G.star D x).card :=
  filter_change left right (G.Inc x)

variable [Fintype V] [DecidableEq J] {b : ℝ}

theorem wall_change (left : A \ B ⊆ D) (right : B \ A ⊆ D)
    (cell : ∀ i, (∑ x ∈ univ.filter (fun x => P.cell x = some i),
      ((G.star D x).card : ℝ)) ≤ b) (I : Finset J) :
    |P.wall B I - P.wall A I| ≤ I.card * b := by
  let U (i : J) := univ.filter (fun x => P.cell x = some i)
  let W (i : J) := (U i).biUnion (G.star D)
  refine (wall_diff P left right I).trans ?_
  unfold Plan.wall
  refine le_trans (Nat.cast_le.mpr (card_le_card (t := I.biUnion W) ?_)) ?_
  · intro e he
    obtain ⟨de,cross⟩ := wall_hit P e I he
    by_cases hit : ∃ i ∈ I, P.cell (G.a e) = some i
    · obtain ⟨i,hi,eq⟩ := hit
      exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
        ⟨G.a e,mem_filter.mpr ⟨mem_univ _,eq⟩,G.mem_star.mpr ⟨de,.inl rfl⟩⟩⟩
    · have other : ∃ i ∈ I, P.cell (G.b e) = some i := by
        by_contra miss
        exact cross (iff_of_false hit miss)
      obtain ⟨i,hi,eq⟩ := other
      exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
        ⟨G.b e,mem_filter.mpr ⟨mem_univ _,eq⟩,G.mem_star.mpr ⟨de,.inr rfl⟩⟩⟩
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ I, b := by
        refine sum_le_sum fun i _ => ?_
        unfold W
        refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
        rw [Nat.cast_sum]
        exact cell i
      _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem signed_change (left : A \ B ⊆ D) (right : B \ A ⊆ D)
    (cell : ∀ i, (∑ x ∈ univ.filter (fun x => P.cell x = some i),
      ((G.star D x).card : ℝ)) ≤ b) (i : J) :
    |P.signed B i - P.signed A i| ≤ b := by
  unfold Plan.signed
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (cell i))
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases ci : P.cell x = some i
  · by_cases hw : x ∈ P.W
    · simp [hw,ci]
    · have h : x ∉ P.W ∧ P.cell x = some i := ⟨hw,ci⟩
      have unit : |if P.side x then (1:ℝ) else -1| = 1 := by cases P.side x <;> norm_num
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left ci,← mul_sub,abs_mul,unit,one_mul]
      exact degree_diff left right x
  · simp [ci]

end MultiTotal.Entry
