import TotalColoring.SpreadMass

/-! The terminal tests on a color are supported on precisely the
vertices missing that color. A recoloring disjoint from the color
leaves these tests unchanged. -/

namespace TotalColoring.Spread

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C D I : Type} [Fintype I] [Fintype D] {G : SimpleGraph V}
    {A B : Classes G C} {U : Finset V} {T : Tests V I} {u : ℝ} {e : D ↪ C}

structure Single (A : Classes G C) (U : Finset V) (T : Tests V I) (c : C) : Prop where
  rows : ∀ j x, x ∈ U → A.free c x →
    ∑ y ∈ U.filter (A.free c), T.w j x y ≤ 2 * 85^4
  extra : ∀ i, ∑ y ∈ U.filter (A.free c), T.a i y ≤ 2 * 85^4

theorem Single.transfer {c : C} (h : Single A U T c) (same : B.free c = A.free c) :
    Single B U T c := by
  constructor
  · rw [same]
    exact h.rows
  · rw [same]
    exact h.extra

theorem Fits.transfer (h : Fits (slice A e) U T u)
    (same : ∀ c ∈ Set.range e, B.free c = A.free c) : Fits (slice B e) U T u := by
  have eq (x : V) : misses (slice B e) x = misses (slice A e) x := by
    refine congrArg Finset.card (filter_congr ?_)
    intro i _
    change B.free (e i) x ↔ A.free (e i) x
    rw [same _ ⟨i,rfl⟩]
  have totals (w) : mass (slice B e) U w = mass (slice A e) U w := by
    simp only [mass, eq]
  constructor
  · simp only [totals, eq]
    exact h.rows
  · simp only [totals]
    exact h.extra

theorem Fits.single (h : Fits (slice A e) U T u) (small : u ≤ 2 * 85^4)
    (c : C) (hc : c ∈ Set.range e) : Single A U T c := by
  obtain ⟨i,rfl⟩ := hc
  have pos (x : V) (hx : A.free (e i) x) : 0 < misses (slice A e) x :=
    (misses_pos _).mpr ⟨i,hx⟩
  have le (w : V → ℝ) (nn : ∀ x, 0 ≤ w x) :
      ∑ y ∈ U.filter (A.free (e i)), w y ≤ mass (slice A e) U w := by
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    split_ifs with hx
    · exact le_mul_of_one_le_left (nn x) (by exact_mod_cast (show 1 ≤ _ from pos x hx))
    · exact mul_nonneg (by positivity) (nn x)
  exact ⟨fun j x hx free => (le _ (fun y => (T.matrix j x y).1)).trans
    ((h.rows j x hx (pos x free)).trans small), fun j =>
    (le _ (fun y => (T.other j y).1)).trans ((h.extra j).trans small)⟩

end
end TotalColoring.Spread
