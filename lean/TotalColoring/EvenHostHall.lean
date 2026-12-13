import Mathlib.Combinatorics.Hall.Finite
import TotalColoring.Extraction

/-!
# Hall's matching for the vertices missed by the first matching

The set W is allowed to meet X. Only vertices of W outside X may be
partners. The same upper bound for missed neighbors controls the loss
from deleting X and the column sums in Hall's count.
-/

namespace TotalColoring.EvenHost

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    {X W : Finset V} {m : ℝ}

theorem partners (pos : 0 < m)
    (miss : ∀ y, degreeTo G X y ≤ m)
    (room : ∀ x ∈ X, 2 * m ≤ degreeTo G W x) :
    ∃ f : ↥X ↪ V, ∀ x, f x ∈ W \ X ∧ G.Adj x.val (f x) := by
  let row : ↥X → Finset V := fun x => (W \ X).filter (G.Adj x.val)
  have lower (x : X) : m ≤ (row x).card := by
    have split := degreeTo_union G (show Disjoint (W \ X) X from sdiff_disjoint) x.val
    have inc : W ⊆ (W \ X) ∪ X := by
      intro y hy
      by_cases hx : y ∈ X
      · exact mem_union_right _ hx
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hx⟩)
    change m ≤ degreeTo G (W \ X) x.val
    linarith only [split, miss x.val, (room x.val x.property).trans (degreeTo_mono G inc x.val)]
  have hall (T : Finset ↥X) : T.card ≤ (T.biUnion row).card := by
    let j : ↥X ↪ V := Function.Embedding.subtype _
    let S := T.map j
    let B := T.biUnion row
    have sub : S ⊆ X := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact u.property
    have low (x : V) (hx : x ∈ S) : m ≤ degreeTo G B x := by
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      have inc : row u ⊆ B.filter (G.Adj (j u)) := by
        intro y hy
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, hu, hy⟩, (mem_filter.mp hy).2⟩
      exact (lower u).trans (by unfold degreeTo; exact_mod_cast card_le_card inc)
    have high (y : V) (_ : y ∈ B) : degreeTo G S y ≤ m :=
      (degreeTo_mono G sub y).trans (miss y)
    have count := (sum_le_sum low).trans ((sum_degreeTo_comm G S B).le.trans (sum_le_sum high))
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, show S.card = T.card from card_map j] at count
    exact_mod_cast le_of_mul_le_mul_right count pos
  obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨⟨f, inj⟩, fun x => mem_filter.mp (ok x)⟩

variable [Fintype V]

theorem count_neighbors (Y : Finset V) (x : V) :
    degreeTo G Y x = ((Y ∩ G.neighborFinset x).card : ℝ) := by
  have eq : Y.filter (G.Adj x) = Y ∩ G.neighborFinset x := by
    ext y
    rw [mem_filter, mem_inter, mem_neighborFinset]
  rw [degreeTo, eq]

theorem partners_of_counts {e t : ℝ} (pos : 0 < e) (large : 37 * e ≤ t)
    (miss : ∀ y, ((X ∩ G.neighborFinset y).card : ℝ) ≤ 18 * e)
    (room : ∀ y, |((W ∩ G.neighborFinset y).card : ℝ) - t| ≤ e) :
    ∃ f : ↥X ↪ V, ∀ x, f x ∈ W \ X ∧ G.Adj x.val (f x) := by
  apply partners G (m := 18 * e) (by positivity)
  · intro y
    rw [count_neighbors]
    exact miss y
  · intro x _
    rw [count_neighbors]
    linarith only [large, (abs_le.mp (room x)).1]

end

end TotalColoring.EvenHost
