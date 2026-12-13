import TotalColoring.SpreadPass
import TotalColoring.SpreadCover
import TotalColoring.BalanceMinimize

/-! Two possibly overlapping passes cover the palette. The
number of misses at each vertex is invariant under recoloring,
so both passes start from the same bound on test totals. -/

namespace TotalColoring.Spread

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {A B : Classes G C} {U : Finset V} {T : Tests V I} {u : ℝ}

theorem misses_cover (a : A.covers) (b : B.covers) (x : V) :
    misses B x = misses A x :=
  Nat.add_left_cancel ((B.free_card_of_cover b x).trans (A.free_card_of_cover a x).symm)

theorem Fits.cover (h : Fits A U T u) (a : A.covers) (b : B.covers) :
    Fits B U T u := by
  have eq (w : V → ℝ) : mass B U w = mass A U w := by simp only [mass, misses_cover a b]
  constructor
  · simp only [eq, misses_cover a b]
    exact h.rows
  · simp only [eq]
    exact h.extra

theorem spread {fine coarse : Finset (Finset V)} {flip : V → Prop}
    (grp : Grouping fine coarse flip) (out : ∀ x ∈ U, ∀ S ∈ coarse, x ∉ S)
    (full : A.covers) (pos : 1 ≤ Fintype.card C)
    (start : Fits A U T (6 * Fintype.card C)) :
    ∃ B : Classes G C, B.covers ∧ Smooth B fine coarse flip ∧ ∀ c, Single B U T c := by
  obtain ⟨k,e,f,lt,both⟩ := cover C pos rfl
  have enough : 6 * (Fintype.card C : ℝ) ≤ root k ^ 4 + 85 * root k ^ 3 := by
    have le : (Fintype.card C : ℝ) < 2 * (2:ℝ)^k := by exact_mod_cast lt
    rw [root_fourth]
    have hn := root_nonneg k
    linarith only [le, show 0 ≤ root k ^ 3 by positivity]
  obtain ⟨B, bf, bg⟩ := smooth A grp full
  obtain ⟨D, df, dg, _, left⟩ :=
    pass grp out k e B bf bg (((start.cover full bf).restrict e).mono enough)
  obtain ⟨E, ef, eg, same, right⟩ :=
    pass grp out k f D df dg (((start.cover full df).restrict f).mono enough)
  refine ⟨E, ef, eg, ?_⟩
  intro c
  by_cases hc : c ∈ Set.range f
  · exact right c hc
  · exact (left c ((both c).resolve_right hc)).transfer (same c hc)

end
end TotalColoring.Spread
