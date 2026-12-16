import MultiMain.Projected
import MultiMain.Envelope

/-! Counting extra neighbors in the projection. Every one comes
from an exchange at this stage or a later addition. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] {d n r s : ℕ}

theorem projected_load {G : SimpleGraph V} {H : SimpleGraph (Copies d × V)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (M : Fin s → SimpleGraph (Copies d × V))
    (load : ∀ z, (added H M z : ℝ) ≤ n * (3 * err d))
    (i : Copies d) (J' : Fin (r + s) → SimpleGraph V)
    (cover : ∀ x y, (selected J').Adj x y → G.Adj x y ∨ (selected M).Adj (i, x) (i, y))
    (cost : ∀ j y, (((H.neighborFinset (j,y)).filter fun z =>
      ¬ (j = z.1 ∧ G.Adj y z.2)).card:ℝ) ≤ 3 * err d)
    (x : V) : (added G J' x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (3 * err d) := by
  let early := (H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)
  let late := (selected M).neighborFinset (i, x) \ H.neighborFinset (i, x)
  have sub : layer i ((selected J').neighborFinset x \ G.neighborFinset x) ⊆ late ∪ early := by
    rintro ⟨j, y⟩ hy
    obtain ⟨eq, inside⟩ := (mem_layer _ _ _).mp hy
    change i = j at eq
    subst j
    obtain ⟨edge, outside⟩ := mem_sdiff.mp inside
    have old : ¬ G.Adj x y := fun adj => outside ((G.mem_neighborFinset x y).mpr adj)
    by_cases hit : (i, y) ∈ H.neighborFinset (i, x)
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hit, fun h => old h.2⟩))
    · have used := (cover x y (((selected J').mem_neighborFinset x y).mp edge)).resolve_left old
      exact mem_union.mpr (.inl (mem_sdiff.mpr
        ⟨((selected M).mem_neighborFinset _ _).mpr used, hit⟩))
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_layer] at count
  have le := Nat.cast_le (α := ℝ) |>.mpr count
  rw [Nat.cast_add] at le
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact le.trans (add_le_add (load (i, x)) (cost i x))


variable [Fintype E] [DecidableEq E] [NeZero d] {G : Graph V E} {C K : Finset E}
    {J : SimpleGraph V} [DecidableRel J.Adj] {q : V → ℕ}

omit [DecidableEq V] in
theorem added_cost (G : Graph V E) (C K : Finset E) (J : SimpleGraph V)
    [DecidableRel J.Adj] (q : V → ℕ) (low : ∀ x, q x ≤ d)
    (bound : ∀ x, ((simpleNames J).deg x:ℝ) + q x ≤ 3 * err d)
    (j : Copies d) (y : V) :
    let H := (successor G C K (simpleNames J) q d).view univ
    (((H.neighborFinset (j,y)).filter fun z =>
      ¬ (j = z.1 ∧ (G.view univ).Adj y z.2)).card:ℝ) ≤ 3 * err d := by
  let H := (successor G C K (simpleNames J) q d).view univ
  have sub : ((H.neighborFinset (j,y)).filter fun z =>
      ¬ (j = z.1 ∧ (G.view univ).Adj y z.2)) ⊆
      ((H.neighborFinset (j,y)).filter fun z => ¬ (j = z.1 ∧ (G.view C).Adj y z.2)) := by
    intro z hz
    obtain ⟨hit,out⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hit,fun h => out ⟨h.1,G.view_mono (subset_univ _) h.2⟩⟩
  have le := (card_le_card sub).trans (fresh_neighbors G C K (simpleNames J) q d low j y)
  exact (Nat.cast_le.mpr le).trans ((Nat.cast_add _ _).trans_le (bound y))

end
end MultiTotal.Stage
