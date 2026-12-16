import MultiSurvive.Credit
import MultiOdd.Away

/-!
For a fixed replacement group it suffices to add the slack to the
number of available incidences avoiding the group. This sum can
only increase when we discard padding edges.
-/

namespace MultiTotal.Stage

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
    {D Y R : Finset E} {W : Finset V} {v : V} {p : ℕ} {a s k loss : ℝ}

theorem free_inside
    (credit : k - loss ≤ (p:ℝ) - (G.star D v).card + (G.star (R ∩ D) v).card)
    (few : ((G.star (R ∩ D) v \ Odd.away G W v).card : ℝ) ≤ k / 10000 + 7)
    (room : 16*a*p + k/10000 + 7 ≤ k - loss) :
    4*a*p ≤ (p:ℝ) - (G.star D v).card ∨
      12*a*p ≤ ((Odd.away G W v ∩ D).card:ℝ) := by
  have sub : G.star (R ∩ D) v ∩ Odd.away G W v ⊆ Odd.away G W v ∩ D := by
    intro e he
    obtain ⟨h,hw⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨hw,(mem_inter.mp (G.mem_star.mp h).1).2⟩
  have count := congrArg (Nat.cast : ℕ → ℝ)
    (card_sdiff_add_card_inter (G.star (R ∩ D) v) (Odd.away G W v))
  rw [Nat.cast_add] at count
  have le := (Nat.cast_le (α := ℝ)).mpr (card_le_card sub)
  by_contra! h
  linarith only [credit,few,room,count,le,h.1,h.2]

theorem free_outside
    (sub : D ⊆ Y) (mark : R ⊆ Y) (bound : (G.star Y v).card ≤ p)
    (outside : s*p/20 ≤ ((Odd.away G W v ∩ R).card:ℝ)) (small : 320*a ≤ s) :
    4*a*p ≤ (p:ℝ) - (G.star D v).card ∨
      12*a*p ≤ ((Odd.away G W v ∩ D).card:ℝ) := by
  have eq (U : Finset E) : G.star (Odd.away G W v ∩ U) v = Odd.away G W v ∩ U := by
    ext e
    exact ⟨fun h => (G.mem_star.mp h).1,fun h =>
      G.mem_star.mpr ⟨h,(G.mem_star.mp (mem_inter.mp h).1).2⟩⟩
  have room : 16*a*p ≤ (p:ℝ) - (G.star Y v).card + (G.star (Odd.away G W v ∩ Y) v).card := by
    rw [eq]
    have le : ((Odd.away G W v ∩ R).card:ℝ) ≤ (Odd.away G W v ∩ Y).card :=
      Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) mark))
    linarith only [outside,le,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) p),
      (Nat.cast_le (α := ℝ)).mpr bound]
  have left := compensation_mono G (Odd.away G W v) v sub room
  rw [eq] at left
  by_contra! h
  linarith only [left,h.1,h.2]

end MultiTotal.Stage
