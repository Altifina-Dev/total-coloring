import TotalColoring.SpreadCut
import TotalColoring.SpreadSingle
import TotalColoring.SpreadScale

/-! Divide one power-of-two palette. Below the threshold the
current coloring already passes every single-color test. -/

namespace TotalColoring.Spread

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
    {fine coarse : Finset (Finset V)} {flip : V → Prop} {U : Finset V}
    {T : Tests V I} (grp : Grouping fine coarse flip)
    (out : ∀ x ∈ U, ∀ S ∈ coarse, x ∉ S)

include grp out

theorem pass (k : ℕ) (e : Fin (2^k) ↪ C) (A : Classes G C)
    (full : A.covers) (good : Smooth A fine coarse flip)
    (start : Fits (slice A e) U T (root k ^ 4 + 85 * root k ^ 3)) :
    ∃ B : Classes G C, B.covers ∧ Smooth B fine coarse flip ∧
      (∀ c, c ∉ Set.range e → B.free c = A.free c) ∧
      ∀ c ∈ Set.range e, Single B U T c := by
  induction k generalizing A with
  | zero =>
    exact ⟨A, full, good, fun _ _ => rfl, start.single (root_small root_zero)⟩
  | succ k ih =>
    by_cases small : root (k+1) < 85
    · exact ⟨A, full, good, fun _ _ => rfl, start.single (root_small small)⟩
    let pair : Fin (2^(k+1)) ≃ Fin (2^k) × Bool :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    obtain ⟨B, bf, bg, fixed, child⟩ :=
      cut e pair grp out full good (le_of_not_gt small) (root_nonneg k) (root_double k) start
    obtain ⟨L, lf, lg, first, left⟩ := ih (half e pair false) B bf bg (child false)
    have keep (c : C) (hc : c ∈ Set.range (half e pair true)) : L.free c = B.free c :=
      first c fun bad => half_apart e pair c bad hc
    obtain ⟨R, rf, rg, second, right⟩ :=
      ih (half e pair true) L lf lg ((child true).transfer keep)
    refine ⟨R, rf, rg, ?_, ?_⟩
    · intro c hc
      exact (second c (mt (half_mem e pair true c) hc)).trans
        ((first c (mt (half_mem e pair false c) hc)).trans (fixed c hc))
    · intro c hc
      rcases half_split e pair c hc with l | r
      · exact (left c l).transfer (second c (half_apart e pair c l))
      · exact right c r

end
end TotalColoring.Spread
