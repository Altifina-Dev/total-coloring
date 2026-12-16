import MultiTotal.BalanceChains
import MultiTotalNext.FirstLinks

/-!
# Avoiding the absorbed vertices

At one center the excluded edge names lie in the bundles to absorbed
vertices of the given shore. No more than two names are lost per such
vertex. Centers for different dominated cores are distinct because
each core consumes more than half of the degree at its center.
-/

namespace MultiTotal.Trade

open Finset
open scoped Classical

variable {V E L I : Type} [Fintype E] (G : Graph V E) (M : G.Painting L)
    (A U : Finset V) (x : V) (late : Finset L) (D : Finset E)

theorem eligible_avoiding (xa : x ∉ A) (mult : ∀ y ∈ A, (G.bundle x y).card ≤ 2)
    (all : ∀ e ∈ D, G.Inc x e ∧ M.color e ∈ late ∧ ∃ y ∈ A, G.Inc y e) :
    ∃ F ⊆ D, (∀ e ∈ F, G.Inc x e ∧ M.color e ∈ late ∧
      ∃ y ∈ A, G.Inc y e ∧ y ∉ U) ∧ D.card ≤ F.card + 2*U.card := by
  let Z := U.filter fun y => y ∈ A
  let lost := Z.biUnion (G.bundle x)
  let F := D \ lost
  have size : lost.card ≤ 2*U.card := by
    have le := sum_le_sum (s := Z) fun y hy => mult y (mem_filter.mp hy).2
    rw [sum_const,nsmul_eq_mul,mul_comm] at le
    exact card_biUnion_le.trans (le.trans (Nat.mul_le_mul_left 2 (card_filter_le _ _)))
  refine ⟨F,sdiff_subset,?_,?_⟩
  · intro e he
    obtain ⟨mem,out⟩ := mem_sdiff.mp he
    obtain ⟨inc,col,y,hy,ey⟩ := all e mem
    refine ⟨inc,col,y,hy,ey,fun hu => out (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hu,hy⟩,?_⟩)⟩
    exact mem_filter.mpr ⟨mem_univ _,fun eq => xa (eq.symm ▸ hy),inc,ey⟩
  · have sub : D ⊆ F ∪ lost := by
      intro e he
      by_cases hl : e ∈ lost
      · exact mem_union_right _ hl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hl⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl size))

theorem eligible {u : ℝ} (xa : x ∉ A) (mult : ∀ y ∈ A, (G.bundle x y).card ≤ 2)
    (all : ∀ e ∈ D, G.Inc x e ∧ M.color e ∈ late ∧ ∃ y ∈ A, G.Inc y e)
    (few : ∀ y ∈ A, y ∉ U → ((late.filter (fun c => M.hit c y)).card : ℝ) ≤ u) :
    ∃ F ⊆ D, (∀ e ∈ F, G.Inc x e ∧ M.color e ∈ late ∧
      ∃ y ∈ A, G.Inc y e ∧ ((late.filter (fun c => M.hit c y)).card : ℝ) ≤ u) ∧
      D.card ≤ F.card + 2*U.card := by
  obtain ⟨F,sub,good,size⟩ := eligible_avoiding G M A U x late D xa mult all
  refine ⟨F,sub,?_,size⟩
  intro e he
  obtain ⟨inc,col,y,hy,ey,out⟩ := good e he
  exact ⟨inc,col,y,hy,ey,few y hy out⟩

theorem centers_injective (S : I → Finset V) (x : I → V) {d : ℕ}
    (degree : ∀ y, G.deg y ≤ d) (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (high : ∀ i, (d:ℝ)/2 < G.edgeTo (S i) (x i)) :
    Function.Injective x := by
  intro i j eq
  by_contra ne
  have budget := (G.edgeTo_le_deg (S i ∪ S j) (x i)).trans (Nat.cast_le.mpr (degree (x i)))
  rw [G.edgeTo_union (apart ne)] at budget
  have hj := high j
  rw [← eq] at hj
  linarith only [budget,high i,hj]

end MultiTotal.Trade
