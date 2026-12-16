import MultiOdd.Potential

/-!
When just one vertex of a group is present, the edges inside the test
set split into the names at that vertex and the edges among the remaining
vertices. The bound on multiplicity applies only to the latter set.
-/

namespace MultiTotal.Odd

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [DecidableEq V] (G : Graph V E) (p : ℕ)

theorem inside_erase_card (U : Finset V) (y : V) :
    (G.inside U).card =
      (G.star (G.inside U) y).card + (G.inside (U.erase y)).card := by
  have eq : G.inside (U.erase y) = (G.inside U).filter (fun e => ¬ G.Inc y e) := by
    ext e
    simp [Graph.inside,Graph.Inc]
    grind
  rw [eq,Graph.star,card_filter_add_card_filter_not]

theorem single {U : Finset V} {y : V} (hy : y ∈ U) (thin : Thin G (U.erase y))
    (big : 3 ≤ U.card) (few : ((G.star (G.inside U) y).card : ℝ) ≤ p / 50)
    (small : ((U.erase y).card : ℝ) < 0.12 * p) :
    (p : ℝ) ≤ phi G p U := by
  have pos : (2 : ℝ) ≤ (U.erase y).card := by
    exact_mod_cast (show 2 ≤ (U.erase y).card by rw [card_erase_of_mem hy]; omega)
  have cap : 2 * ((G.inside (U.erase y)).card : ℝ) ≤
      2 * (U.erase y).card * (U.erase y).card := by
    exact_mod_cast thin.inside.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have gap := mul_lt_mul_of_pos_left small (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) pos)
  have room := mul_le_mul_of_nonneg_left pos (Nat.cast_nonneg (α := ℝ) p)
  rw [phi_eq,← card_erase_add_one hy,inside_erase_card G U y,Nat.cast_add,
    Nat.cast_one,Nat.cast_add]
  apply le_of_lt
  linarith only [cap,gap,room,few,Nat.cast_nonneg (α := ℝ) p]

end MultiTotal.Odd
