import MultiOdd.Charge
import MultiOdd.Pairs
import MultiOdd.RepSlack

/-! Edges at the center and edges between representatives are
disjoint sets of names. The former are forced into the cut if
all representatives are on the side opposite the center. -/

namespace MultiTotal.Odd

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype E] [Fintype C]
    (G : Graph V E) (p : ℕ) (U S : Finset V) (y : V) (f : C ↪ V)
    (g : C → ℕ) {z k e : ℕ}

private theorem rep_cut_subset {T : Finset V} (group : S = insert y T) :
    G.boundary U ∩ G.inside T ⊆ G.boundary U ∩ G.inside S := by
  intro a ha
  obtain ⟨cut,h⟩ := mem_inter.mp ha
  obtain ⟨all,left,right⟩ := mem_filter.mp h
  rw [group]
  exact mem_inter.mpr ⟨cut,mem_filter.mpr
    ⟨all,mem_insert_of_mem left,mem_insert_of_mem right⟩⟩

private theorem center_cut {T : Finset V} (group : S = insert y T) (away : y ∉ T)
    (closed : G.star univ y ⊆ G.inside S) (opp : ∀ x ∈ T, ¬ (x ∈ U ↔ y ∈ U)) :
    (G.boundary U ∩ G.inside T).card + G.deg y ≤ (G.boundary U ∩ G.inside S).card := by
  have apart : Disjoint (G.boundary U ∩ G.inside T) (G.star univ y) := by
    refine disjoint_left.mpr fun a ha he => ?_
    obtain ⟨_,left,right⟩ := mem_filter.mp (mem_inter.mp ha).2
    rcases (G.mem_star.mp he).2 with h | h
    · exact away (h ▸ left)
    · exact away (h ▸ right)
  rw [Graph.deg,← card_union_of_disjoint apart]
  refine card_le_card (union_subset (rep_cut_subset G U S y group) ?_)
  intro a ha
  have inside := closed ha
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,inside⟩
  rw [group] at inside
  obtain ⟨_,left,right⟩ := mem_filter.mp inside
  rcases (G.mem_star.mp ha).2 with h | h
  · have ne : G.b a ≠ y := fun eq => G.ne a (h.trans eq.symm)
    rw [h,iff_comm]
    exact opp _ ((mem_insert.mp right).resolve_left ne)
  · have ne : G.a a ≠ y := fun eq => G.ne a (eq.trans h.symm)
    rw [h]
    exact opp _ ((mem_insert.mp left).resolve_left ne)

private theorem center_piece (group : S = insert y (univ.map f)) (away : y ∉ univ.map f)
    (deg : G.deg y = z) (closed : G.star univ y ⊆ G.inside S) :
    ((G.boundary U ∩ G.inside (univ.map f)).card:ℝ) +
      centerCost p z (present f U).card (Fintype.card C - (present f U).card)
        (decide (y ∈ U)) ≤
      (if y ∈ U then (p:ℝ) - z else 0) + (G.boundary U ∩ G.inside S).card := by
  have basic : ((G.boundary U ∩ G.inside (univ.map f)).card:ℝ) ≤
      (G.boundary U ∩ G.inside S).card :=
    Nat.cast_le.mpr (card_le_card (rep_cut_subset G U S y group))
  have forced (opp : ∀ x ∈ univ.map f, ¬ (x ∈ U ↔ y ∈ U)) :
      ((G.boundary U ∩ G.inside (univ.map f)).card:ℝ) + z ≤
        (G.boundary U ∩ G.inside S).card := by
    rw [← deg,← Nat.cast_add]
    exact Nat.cast_le.mpr (center_cut G U S y group away closed opp)
  by_cases hy : y ∈ U
  · by_cases hi : (present f U).card = 0
    · have h := forced (by
        intro x hx iff
        obtain ⟨a,_,rfl⟩ := mem_map.mp hx
        have ha := (mem_present f U).mpr (iff.mpr hy)
        rw [card_eq_zero.mp hi] at ha
        exact notMem_empty _ ha)
      simp [centerCost,hy,hi]
      linarith only [h]
    · simp [centerCost,hy,hi]
      linarith only [basic]
  · by_cases ho : Fintype.card C - (present f U).card = 0
    · have h := forced (by
        intro x hx iff
        obtain ⟨a,_,rfl⟩ := mem_map.mp hx
        have le := card_le_univ (present f U)
        have eq : present f U = univ := eq_univ_of_card _ (by omega)
        exact hy (iff.mp ((mem_present f U).mp (by rw [eq]; exact mem_univ a))))
      simpa [centerCost,hy,ho] using h
    · simpa [centerCost,hy,ho] using basic

theorem center_sum (group : S = insert y (univ.map f)) (away : y ∉ univ.map f)
    (deg : G.deg y = z) (reps : ∀ x, slack G p (f x) = g x) :
    (∑ x ∈ U ∩ S, slack G p x) = ((∑ x ∈ present f U, g x : ℕ):ℝ) +
      (if y ∈ U then (p:ℝ) - z else 0) := by
  have eq : U ∩ univ.map f = (present f U).map f := by
    ext x
    simp only [mem_inter,mem_map,mem_univ,true_and,mem_present]
    grind
  have part : (∑ x ∈ U ∩ univ.map f, slack G p x) = ((∑ x ∈ present f U, g x : ℕ):ℝ) := by
    rw [eq,sum_map,Nat.cast_sum]
    exact sum_congr rfl fun x _ => reps x
  by_cases hy : y ∈ U
  · have ins : U ∩ S = insert y (U ∩ univ.map f) := by
      rw [group]
      ext x
      simp only [mem_inter,mem_insert]
      grind
    rw [ins,sum_insert (by simp [away]),part,add_comm,slack,deg]
    simp [hy]
  · have same : U ∩ S = U ∩ univ.map f := by
      rw [group]
      ext x
      simp only [mem_inter,mem_insert]
      grind
    simpa [same,hy] using part

theorem center_lower (group : S = insert y (univ.map f)) (away : y ∉ univ.map f)
    (deg : G.deg y = z) (closed : G.star univ y ⊆ G.inside S)
    (reps : ∀ x, slack G p (f x) = g x)
    (cross : e * layer p k ≤ (G.boundary U ∩ G.inside (univ.map f)).card) :
    ((e * layer p k : ℕ):ℝ) + ((∑ x ∈ present f U, g x : ℕ):ℝ) +
      centerCost p z (present f U).card (Fintype.card C - (present f U).card)
        (decide (y ∈ U)) ≤ charge G p U S := by
  rw [charge,center_sum G p U S y f g group away deg reps]
  have cut := Nat.cast_le (α := ℝ) |>.mpr cross
  linarith only [cut,center_piece G p U S y f group away deg closed]

end
end MultiTotal.Odd
