import TotalColoring.Selection
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting the nonadjacent pairs for the vacancy saving

Discard ordered nonadjacent pairs that meet a missed vertex. Number the
remaining vertices to retain one orientation of each surviving pair.
Only the neighbourhood must be finite.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Ordered pairs with neither a diagonal nor a graph edge when `J`
is the closed neighbourhood map. -/
def nonedges (J : V → Finset V) (N : Finset V) : Finset (V × V) :=
  (N ×ˢ N).filter (fun i => i.2 ∉ J i.1)

theorem mem_nonedges {J : V → Finset V} {N : Finset V} {i : V × V} :
    i ∈ nonedges J N ↔ i.1 ∈ N ∧ i.2 ∈ N ∧ i.2 ∉ J i.1 := by
  simp only [nonedges, mem_filter, mem_product, and_assoc]

/-- Only the missed vertices in `N` can cost a pair. This estimate
allows the same missed pair to be charged at both ends. -/
theorem nonedges_loss (J : V → Finset V) (N M : Finset V) :
    (nonedges J N).card ≤ (nonedges J (N \ M)).card + 2 * (N ∩ M).card * N.card := by
  have sub : nonedges J N ⊆ nonedges J (N \ M) ∪
      (((N ∩ M) ×ˢ N) ∪ (N ×ˢ (N ∩ M))) := by
    intro i hi
    obtain ⟨hy, hz, hyz⟩ := mem_nonedges.mp hi
    by_cases h : i.1 ∈ M
    · exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_inter.mpr ⟨hy, h⟩, hz⟩))
    by_cases k : i.2 ∈ M
    · exact mem_union_right _ (mem_union_right _
        (mem_product.mpr ⟨hy, mem_inter.mpr ⟨hz, k⟩⟩))
    exact mem_union_left _ (mem_nonedges.mpr
      ⟨mem_sdiff.mpr ⟨hy, h⟩, mem_sdiff.mpr ⟨hz, k⟩, hyz⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add_left
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, mul_comm N.card, two_mul, add_mul]

/-- A fixed orientation can be chosen without putting an order on
the ambient vertex type. -/
theorem orient_nonedges (J : V → Finset V) (N : Finset V)
    (refl : ∀ y ∈ N, y ∈ J y)
    (symm : ∀ y ∈ N, ∀ z ∈ N, z ∈ J y → y ∈ J z) :
    ∃ H ⊆ nonedges J N, (nonedges J N).card ≤ 2 * H.card ∧
      ∀ i ∈ H, i.swap ∉ H := by
  let rank := fun y : V => if h : y ∈ N then (N.equivFin ⟨y, h⟩).val else 0
  have inj (y z : V) (hy : y ∈ N) (hz : z ∈ N) (h : rank y = rank z) : y = z := by
    simp only [rank, dite_eq_left hy, dite_eq_left hz] at h
    exact congrArg Subtype.val (N.equivFin.injective (Fin.ext h))
  let H := (nonedges J N).filter (fun i => rank i.1 < rank i.2)
  refine ⟨H, filter_subset _ _, ?_, ?_⟩
  · have sub : nonedges J N ⊆ H ∪ H.image Prod.swap := by
      intro i hi
      obtain ⟨hy, hz, hyz⟩ := mem_nonedges.mp hi
      rcases lt_trichotomy (rank i.1) (rank i.2) with h | h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, h⟩)
      · exact (hyz ((inj i.1 i.2 hy hz h) ▸ refl i.1 hy : i.2 ∈ J i.1)).elim
      · have rev : i.swap ∈ nonedges J N :=
          mem_nonedges.mpr ⟨hz, hy, fun h' => hyz (symm _ hz _ hy h')⟩
        exact mem_union_right _ (mem_image.mpr
          ⟨i.swap, mem_filter.mpr ⟨rev, h⟩, Prod.swap_swap _⟩)
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  · intro i hi hs
    exact Nat.lt_asymm (mem_filter.mp hi).2 (mem_filter.mp hs).2

/-- The missing-vertex bound `m` may be taken to be twice the balance
constant times the cube root of the degree. The explicit error budget
isolates the large-degree comparison. -/
theorem many_nonedges (J : V → Finset V) (N M : Finset V)
    (refl : ∀ y ∈ N, y ∈ J y)
    (symm : ∀ y ∈ N, ∀ z ∈ N, z ∈ J y → y ∈ J z)
    {β Δ m : ℝ} (hN : (N.card : ℝ) ≤ Δ) (hM : ((N ∩ M).card : ℝ) ≤ m)
    (loss : 2 * m * Δ ≤ β * Δ ^ 2 / 4 - β * Δ ^ 2 / 10)
    (many : β * Δ ^ 2 / 4 ≤ (nonedges J N).card) :
    ∃ H ⊆ nonedges J (N \ M), β * Δ ^ 2 / 20 ≤ H.card ∧
      ∀ i ∈ H, i.swap ∉ H := by
  obtain ⟨H, hsub, hsize, horient⟩ := orient_nonedges J (N \ M)
    (fun y hy => refl y (mem_sdiff.mp hy).1)
    (fun y hy z hz => symm y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1)
  refine ⟨H, hsub, ?_, horient⟩
  have hm : 0 ≤ m := (Nat.cast_nonneg _).trans hM
  have hdrop : 2 * ((N ∩ M).card : ℝ) * N.card ≤ 2 * m * Δ :=
    mul_le_mul (by linarith only [hM]) hN (Nat.cast_nonneg _) (by positivity)
  have h₁ : ((nonedges J N).card : ℝ) ≤
      (nonedges J (N \ M)).card + 2 * ((N ∩ M).card : ℝ) * N.card := by
    exact_mod_cast nonedges_loss J N M
  have h₂ : ((nonedges J (N \ M)).card : ℝ) ≤ 2 * H.card := by
    exact_mod_cast hsize
  linarith only [h₁, h₂, hdrop, loss, many]

end

end TotalColoring.Selection
