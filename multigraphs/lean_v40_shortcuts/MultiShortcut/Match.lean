import MultiShortcut.Clique
import MultiStep.Match
import MultiStep.Completion

/-! Proposition 14.7. The matching matrix keeps the two-shore
completion of Section 9. On an ordinary core the second shore is
empty, and a free vertex chooses uniformly among all other free
vertices of that core. -/

namespace MultiTotal.Shortcut

open Finset Matrix Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype I]
    (G : Graph V E) (U : Finset E) (A B : I → Finset V) (S : Finset V)

def matching : Matrix V V ℝ :=
  matchMatrix G U A B + clique A B (freeMass G U) 1

structure MatchingLaw (δ : ℝ) : Prop where
  kernel : Kernel (matching G U A B)
  diag : ∀ x, matching G U A B x x = 0
  lower : ∀ x, matchGood G U S x → 1 - δ ≤ ∑ y, matching G U A B x y
  zero : ∀ x, ¬ matchGood G U S x → ∀ y, matching G U A B x y = 0
  support : ∀ x y, 0 < matching G U A B x y →
    (∃! e, e ∈ U ∧ e ∈ G.bundle x y) ∨
      (G.star U x = ∅ ∧ G.star U y = ∅ ∧
        ∃ i, (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i) ∨
          (B i = ∅ ∧ x ∈ A i ∧ y ∈ A i ∧ x ≠ y))

theorem matching_edge (hm : G.Matching U) {x y : V} {e : E}
    (hit : e ∈ U) (edge : e ∈ G.bundle x y) : matching G U A B x y = 1 := by
  have mem : e ∈ G.star U x := G.mem_star.mpr ⟨hit,(mem_filter.mp edge).2.2.1⟩
  have no : freeMass G U x = 0 :=
    (freeMass_eq G U hm x).trans (ite_eq_left ⟨e,mem⟩)
  rw [matching,Matrix.add_apply,match_edge G U A B hm hit edge]
  simp [clique,no]

theorem matching_support (hm : G.Matching U) (x y : V) (pos : 0 < matching G U A B x y) :
    (∃! e, e ∈ U ∧ e ∈ G.bundle x y) ∨
      (G.star U x = ∅ ∧ G.star U y = ∅ ∧
        ∃ i, (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i) ∨
          (B i = ∅ ∧ x ∈ A i ∧ y ∈ A i ∧ x ≠ y)) := by
  by_cases zero : clique A B (freeMass G U) 1 x y = 0
  · rw [matching,Matrix.add_apply,zero,add_zero] at pos
    rcases match_support G U A B hm x y pos with h | ⟨fx,fy,i,xy⟩
    · exact Or.inl h
    · exact Or.inr ⟨fx,fy,i,xy.imp_right Or.inl⟩
  obtain ⟨i,inside⟩ := clique_support A B _ _ zero
  refine Or.inr ⟨?_,?_,i,Or.inr (Or.inr inside)⟩
  · apply not_nonempty_iff_eq_empty.mp
    intro hit
    have no := (freeMass_eq G U hm x).trans (ite_eq_left hit)
    exact zero (by simp [clique,no])
  · apply not_nonempty_iff_eq_empty.mp
    intro hit
    have no := (freeMass_eq G U hm y).trans (ite_eq_left hit)
    exact zero (by simp [clique,no])

omit [Fintype V] [Fintype I] in
private theorem no_entry {x : V} (hx : G.star U x = ∅) (y : V) :
    actual G U 1 x y = 0 := by
  have empty : U ∩ G.bundle x y = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hit,edge⟩ := mem_inter.mp he
    have mem : e ∈ G.star U x := G.mem_star.mpr ⟨hit,(mem_filter.mp edge).2.2.1⟩
    exact notMem_empty e (hx ▸ mem)
  simp [actual_apply,empty]

variable [DecidableEq V]

theorem matching_cross (hm : G.Matching U)
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    {i : I} {x y : V} (hx : x ∈ A i) (hy : y ∈ B i)
    (fx : G.star U x = ∅) (fy : G.star U y = ∅) :
    matching G U A B x y = 1 / max (∑ z ∈ A i, freeMass G U z)
      (∑ z ∈ B i, freeMass G U z) := by
  rw [matching,Matrix.add_apply,match_cross G U A B hm dis hx hy fx fy,
    clique_paired A B _ _ dis ⟨y,hy⟩ (mem_union_left _ hx),add_zero]

theorem matching_ordinary (hm : G.Matching U)
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    {i : I} {x y : V} (ord : B i = ∅) (hx : x ∈ A i) (hy : y ∈ A i) (ne : x ≠ y)
    (fx : G.star U x = ∅) (fy : G.star U y = ∅) :
    matching G U A B x y = 1 / ((∑ z ∈ A i, freeMass G U z) - 1) := by
  rw [matching,Matrix.add_apply,matchMatrix,Matrix.add_apply,no_entry G U fx,
    short_on A B _ dis (mem_union_left _ hx),clique_entry A B _ _ dis ord hx hy ne,
    freeMass_eq G U hm x,freeMass_eq G U hm y,fx,fy]
  simp [ord]

private theorem ordinary_total {m w : ℝ} (one : m = 0 ∨ m = 1) (pos : 1 < w) :
    1 - m + m * (w - m) / (w - 1) = 1 := by
  rcases one with rfl | rfl
  · simp
  · simp [sub_ne_zero.mpr pos.ne']

theorem matching_law (hm : G.Matching U) (zones : Zones A B S)
    {δ : ℝ} (dn : 0 ≤ δ)
    (ord : ∀ i, B i = ∅ → 1 < ∑ z ∈ A i, freeMass G U z)
    (pos : ∀ i, (B i).Nonempty →
      0 < max (∑ z ∈ A i, freeMass G U z) (∑ z ∈ B i, freeMass G U z))
    (gap : ∀ i, (B i).Nonempty →
      |(∑ z ∈ A i, freeMass G U z) - (∑ z ∈ B i, freeMass G U z)| ≤
        δ * max (∑ z ∈ A i, freeMass G U z) (∑ z ∈ B i, freeMass G U z)) :
    MatchingLaw G U A B S δ := by
  have zero (x : V) (bad : ¬ matchGood G U S x) (y : V) :
      matching G U A B x y = 0 := by
    have live : x ∈ S := by_contra fun hx => bad fun h => (hx h).elim
    have free : G.star U x = ∅ := not_nonempty_iff_eq_empty.mp fun hit => bad fun _ => hit
    rw [matching,Matrix.add_apply,clique_outside A B _ _ (zones.out x live),add_zero,
      matchMatrix,Matrix.add_apply,no_entry G U free,zero_add,
      short_outside A B _ (zones.out x live)]
  have row (x : V) (good : matchGood G U S x) :
      1 - δ ≤ ∑ y, matching G U A B x y ∧ (∑ y, matching G U A B x y) ≤ 1 := by
    have base : ∑ y, actual G U 1 x y = 1 - freeMass G U x := by
      rw [freeMass,sub_sub_cancel]
    simp only [matching,matchMatrix,Matrix.add_apply,sum_add_distrib,base]
    by_cases live : x ∈ S
    · simp only [short_outside A B _ (zones.out x live),clique_outside A B _ _ (zones.out x live),
        sum_const_zero,add_zero,freeMass_eq G U hm x,ite_eq_left (good live),sub_zero]
      exact ⟨sub_le_self _ dn,le_rfl⟩
    obtain ⟨i,hi⟩ := zones.cover x live
    rcases (B i).eq_empty_or_nonempty with empty | pair
    · have a : x ∈ A i := by simpa only [empty,union_empty] using hi
      have one : freeMass G U x = 0 ∨ freeMass G U x = 1 := by
        rw [freeMass_eq G U hm x]
        split <;> simp
      rw [short_row_left A B _ zones.ab zones.dis a,clique_row A B _ _ zones.dis empty a,
        empty,sum_empty,mul_zero,zero_div,add_zero,ordinary_total one (ord i empty)]
      exact ⟨sub_le_self _ dn,le_rfl⟩
    simp only [clique_paired A B _ _ zones.dis pair hi,sum_const_zero,add_zero]
    obtain ⟨lo,up⟩ := freeMass_range G U hm x
    rcases mem_union.mp hi with a | b
    · rw [short_row_left A B _ zones.ab zones.dis a]
      exact row_fraction (pos i pair) (gap i pair) lo up
    · rw [short_row_right A B _ zones.ab zones.dis b]
      exact row_fraction_rev (pos i pair) (gap i pair) lo up
  refine ⟨⟨?_,?_,?_⟩,?_,fun x hx => (row x hx).1,zero,matching_support G U A B hm⟩
  · intro x y
    have nn (v : V) := (freeMass_range G U hm v).1
    exact add_nonneg (add_nonneg (actual_nonneg G U zero_le_one x y)
      (short_nonneg A B _ nn x y)) (clique_nonneg A B _ _ nn (fun i h => (ord i h).le) x y)
  · rw [matching,matchMatrix,transpose_add,transpose_add,actual_sym,short_sym,clique_sym]
  · intro x
    by_cases good : matchGood G U S x
    · exact (row x good).2
    simp [zero x good]
  · intro x
    rw [matching,Matrix.add_apply,clique_diag,add_zero,matchMatrix,Matrix.add_apply,
      actual_diag,short_diag A B _ zones.ab,zero_add]

end
end MultiTotal.Shortcut
