import MultiDistribution.System

/-! In Lemma 14.4, any odd piece contains a whole group. If it consisted
only of regular vertices, its cost together with the misses of one
group elsewhere would already exceed one. -/

namespace MultiTotal.Distribution

open Finset
open scoped Classical

variable {V E I C : Type} [DecidableEq C]

def piece (c : V → C) (S : Finset V) (i : C) := S.filter fun x => c x = i

theorem odd_piece [Fintype C] (c : V → C) {S : Finset V} (odd : Odd S.card) :
    ∃ j, Odd (piece c S j).card := by
  have total : S.card = ∑ j, (piece c S j).card :=
    card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)
  rw [total] at odd
  by_contra no
  apply Nat.not_even_iff_odd.mpr odd
  exact Finset.even_sum _ fun j _ => Nat.not_odd_iff_even.mp fun h => no ⟨j,h⟩

theorem piece_boundary [Fintype E] [DecidableEq E] (G : Graph V E) (c : V → C)
    {F H : Finset E} (sub : H ⊆ F) (localH : ∀ e ∈ H, c (G.a e) = c (G.b e))
    (S : Finset V) (j : C) : G.boundary (piece c S j) ∩ H ⊆ G.boundary S ∩ F := by
  intro e he
  obtain ⟨cut,edge⟩ := mem_inter.mp he
  refine mem_inter.mpr ⟨?_,sub edge⟩
  simp only [Graph.boundary,mem_filter,mem_univ,true_and,piece] at cut ⊢
  intro eq
  exact cut (and_congr eq (by rw [localH e edge]))

theorem copy_reduce [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype C]
    (G : Graph V E) (F H : Finset E) (w : ℝ) (m : V → ℝ)
    (M : Finset V) (B : I → Finset V) (c : V → C) {δ : ℝ}
    (sub : H ⊆ F) (wn : 0 ≤ w) (mn : ∀ x, 0 ≤ m x) (dp : 0 < δ)
    (gr : Groups M B) (same : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, c x = c y)
    (localH : ∀ e ∈ H, c (G.a e) = c (G.b e))
    (large : ∀ i, 2 * δ ≤ ∑ x ∈ B i, m x)
    (regular : ∀ T ⊆ M, T.Nonempty →
      1 - δ ≤ w * (G.boundary T ∩ H).card + ∑ x ∈ T, m x)
    {S : Finset V} (odd : Odd S.card) (whole : ∀ i, (B i ∩ S).Nonempty → B i ⊆ S)
    (someGroup : ∃ i, B i ⊆ S)
    (low : w * (G.boundary S ∩ F).card + ∑ x ∈ S, m x < 1) :
    ∃ j, Odd (piece c S j).card ∧
      (∀ i, (B i ∩ piece c S j).Nonempty → B i ⊆ piece c S j) ∧
      (∃ i, B i ⊆ piece c S j) ∧
      w * (G.boundary (piece c S j) ∩ H).card + (∑ x ∈ piece c S j, m x) < 1 := by
  obtain ⟨j,parity⟩ := odd_piece c odd
  let T := piece c S j
  have ts : T ⊆ S := filter_subset _ _
  have full : ∀ i, (B i ∩ T).Nonempty → B i ⊆ T := by
    rintro i ⟨x,hx⟩ y hy
    obtain ⟨bx,tx⟩ := mem_inter.mp hx
    have eq : c x = j := (mem_filter.mp tx).2
    exact mem_filter.mpr ⟨whole i ⟨x,mem_inter.mpr ⟨bx,ts tx⟩⟩ hy,(same i y hy x bx).trans eq⟩
  have cut : w * (G.boundary T ∩ H).card ≤ w * (G.boundary S ∩ F).card :=
    mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (piece_boundary G c sub localH S j))) wn
  have cost : ∀ U ⊆ S, (∑ x ∈ U, m x) ≤ ∑ x ∈ S, m x :=
    fun _ hu => sum_le_sum_of_subset_of_nonneg hu fun x _ _ => mn x
  refine ⟨j,parity,full,?_,(add_le_add cut (cost T ts)).trans_lt low⟩
  by_contra none
  have avoid : ∀ x ∈ T, ∀ i, x ∉ B i :=
    fun x tx i bx => none ⟨i,full i ⟨x,mem_inter.mpr ⟨bx,tx⟩⟩⟩
  have reg : T ⊆ M := fun x hx => (gr.regular x).mpr (avoid x hx)
  obtain ⟨i,bi⟩ := someGroup
  have sep : Disjoint T (B i) := disjoint_left.mpr fun x hx => avoid x hx i
  have pay := cost (T ∪ B i) (union_subset ts bi)
  rw [sum_union sep] at pay
  have lower := regular T reg (card_pos.mp (Odd.pos parity))
  linarith only [cut,lower,pay,large i,low,dp]

end MultiTotal.Distribution
