import TotalColoring.BalanceSlice
import TotalColoring.BalanceSignalsData
import TotalColoring.SpreadIncidence

/-! A test on a palette counts one copy of a vertex for each
missing color. Passing to a subpalette can only reduce the mass. -/

namespace TotalColoring.Spread

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C D I : Type} [Fintype C] [Fintype D] {G : SimpleGraph V}
    (A : Classes G C) (U : Finset V)

def misses (x : V) := (univ.filter fun c => A.free c x).card

def mass (w : V → ℝ) := ∑ x ∈ U, (misses A x : ℝ) * w x

def site (z : ↥(holes A U)) := z.val.1

theorem mass_eq (w : V → ℝ) :
    mass A U w = ∑ z : ↥(holes A U), w (site A U z) := by
  unfold mass site
  rw [sum_coe_sort (holes A U) (fun z => w z.1)]
  simp only [holes, sum_filter, sum_product, misses, ← sum_boole, sum_mul, ite_mul,
    one_mul, zero_mul]

theorem misses_pos {x : V} : 0 < misses A x ↔ ∃ c, A.free c x := by
  simp [misses, card_pos, Finset.Nonempty]

theorem misses_slice (e : D ↪ C) (x : V) : misses (slice A e) x ≤ misses A x := by
  apply card_le_card_of_injOn e
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
  · exact e.injective.injOn

theorem mass_slice (e : D ↪ C) (w : V → ℝ) (nn : ∀ x, 0 ≤ w x) :
    mass (slice A e) U w ≤ mass A U w :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (misses_slice A e x)) (nn x)

variable [Fintype I] (T : Tests V I) {u : ℝ}

structure Fits (u : ℝ) : Prop where
  rows : ∀ j x, x ∈ U → 0 < misses A x → mass A U (T.w j x) ≤ u
  extra : ∀ i, mass A U (T.a i) ≤ u

variable {A U T}

theorem Fits.restrict (h : Fits A U T u) (e : D ↪ C) : Fits (slice A e) U T u where
  rows j x hx pos := (mass_slice A U e _ (fun y => (T.matrix j x y).1)).trans
    (h.rows j x hx (pos.trans_le (misses_slice A e x)))
  extra i := (mass_slice A U e _ (fun y => (T.other i y).1)).trans (h.extra i)

theorem Fits.mono (h : Fits A U T u) {v : ℝ} (le : u ≤ v) : Fits A U T v where
  rows j x hx pos := (h.rows j x hx pos).trans le
  extra i := (h.extra i).trans le

theorem Fits.divide [DecidableEq V] {s : ℝ} (h : Fits A U T (s ^ 4 + 85 * s ^ 3)) :
    Divide.Fits (T.weight (site A U)) s := by
  rintro (⟨j, x, hx⟩ | i)
  · obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    obtain ⟨hz,free⟩ := mem_holes.mp z.property
    have row := h.rows j z.val.1 hz ((misses_pos A).mpr ⟨z.val.2, free⟩)
    rw [mass_eq] at row
    exact row
  · rw [← show mass A U (T.a i) = ∑ z, T.weight (site A U) (.inr i) z from mass_eq A U _]
    exact h.extra i

end
end TotalColoring.Spread
