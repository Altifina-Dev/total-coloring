import TotalColoring.Closed

/-! A constraint neighborhood large enough to trigger the saving
argument consists entirely of original exterior neighbors. Hence the
preliminary missed-neighbor estimate need only concern ordinary edges. -/

namespace TotalColoring.Extraction.Contacts

open Finset LargeCore
open scoped Classical

variable {V U : Type} [Fintype V] [DecidableEq U]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {w θ : ℝ} {X : Finset V} {T : Finset (Finset V)}
    (h : Contacts G d w X T)

include h

theorem original (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (x : V)
    (high : (1 - w ^ 2 / 100) * d ≤ ((constraint G d θ X T).degree x : ℝ)) :
    (constraint G d θ X T).neighborFinset x ⊆ X.filter (G.Adj x) := by
  let J := constraint G d θ X T
  have sub := (h.neighbors hd ht pos tiny x).1
  have eq : X.filter (J.Adj x) = J.neighborFinset x := by
    ext y
    exact ⟨fun hy => (J.mem_neighborFinset x y).mpr (mem_filter.mp hy).2,
      fun hy => mem_filter.mpr ⟨sub hy, (J.mem_neighborFinset x y).mp hy⟩⟩
  have light : ¬ Heavy G d θ T x := by
    intro heavy
    have row : degreeTo J X x ≤ degreeTo G X x + θ * d / 100 := by
      simpa only [ite_eq_left heavy] using h.constraint_row hd ht pos tiny x (Subset.refl X)
    rw [degreeTo, eq, J.card_neighborFinset_eq_degree] at row
    unfold J at row
    have dp : (0 : ℝ) < d := by positivity
    linarith only [row, h.heavy_low heavy, mul_pos ht dp, mul_le_mul_of_nonneg_right beta dp.le, high]
  intro y hy
  refine mem_filter.mpr ⟨sub hy, ?_⟩
  rcases ((J.mem_neighborFinset x y).mp hy).2.2.2 with adj | ⟨S, hs, contact, _⟩
  · exact adj
  · exact (light ⟨S, hs, contact⟩).elim

theorem closed_misses (j : V ↪ U) {Y : Finset U} (incl : ∀ x ∈ X, j x ∈ Y)
    (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (small : w ^ 2 ≤ 1)
    (u : U) (hu : u ∈ Y)
    (high : (1 - w ^ 2 / 100) * d ≤ ((closed G d θ X T j Y u).erase u).card)
    (miss : Finset U) (b : ℝ)
    (few : ∀ x ∈ X, (((X.filter (G.Adj x)).map j ∩ miss).card : ℝ) ≤ b) :
    ((((closed G d θ X T j Y u).erase u) ∩ miss).card : ℝ) ≤ b := by
  have inside : ∃ x ∈ X, j x = u := by
    by_contra! no
    rw [closed_other j hu no, erase_singleton, card_empty, Nat.cast_zero] at high
    exact (not_le_of_gt (mul_pos (by linarith only [small]) (show 0 < (d : ℝ) by positivity))) high
  obtain ⟨x, hx, rfl⟩ := inside
  rw [erased j incl x hx] at high ⊢
  rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at high
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (few x hx)
  intro z hz
  obtain ⟨hey, hit⟩ := mem_inter.mp hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hey
  exact mem_inter.mpr ⟨mem_map.mpr ⟨y, h.original hd ht pos tiny beta x high hy, rfl⟩, hit⟩

end TotalColoring.Extraction.Contacts
