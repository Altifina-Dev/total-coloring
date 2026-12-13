import TotalColoring.StagesData

/-! Charge a surviving edge outside the original graph either to
the first restoration or to the later stages. The same restoration
bound controls the degree of the union with all earlier edges. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

variable {V K : Type} [Fintype V] [DecidableEq V] {d N t r : ℕ} {g β γ : ℝ}
    {G F : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph (Copies d × V)} [DecidableRel H.Adj]
    {A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}
    {J : Fin r → SimpleGraph V}

theorem step_envelope [DecidableRel F.Adj] (D : SimpleGraph V) [DecidableRel D.Adj]
    (step : Step G F H A Y Z U X J t N g β γ) (sub : G ≤ F) (z : Copies d × V) :
    ((clone (Copies d) F ⊔ H).degree z : ℝ) ≤ F.degree z.2 + 5 * err d ∧
    (excess H (clone (Copies d) D) z : ℝ) ≤ excess G D z.2 + 5 * err d := by
  obtain ⟨i, x⟩ := z
  let w (_ : V) := ⌊5 * err d⌋₊
  have cap : (w x : ℝ) ≤ 5 * err d := Nat.floor_le (by unfold err; positivity)
  have cost (j : Copies d) (y : V) :
      ((H.neighborFinset (j, y)).filter fun z => ¬(j = z.1 ∧ G.Adj y z.2)).card ≤ w y :=
    Nat.le_floor (step.cost j y)
  have deg := Nat.cast_le (α := ℝ) |>.mpr (envelope_degree G F H w sub cost i x)
  have exc := Nat.cast_le (α := ℝ) |>.mpr (excess_restore G D H w cost i x)
  rw [Nat.cast_add] at deg exc
  exact ⟨deg.trans (add_le_add_right cap _), exc.trans (add_le_add_right cap _)⟩

theorem step_load (step : Step G F H A Y Z U X J t N g β γ) {s n : ℕ}
    (M : Fin s → SimpleGraph (Copies d × V))
    (load : ∀ z, (added H M z : ℝ) ≤ n * (5 * err d))
    (i : Copies d) (J' : Fin (r + s) → SimpleGraph V)
    (cover : ∀ x y, (selected J').Adj x y → G.Adj x y ∨ (selected M).Adj (i, x) (i, y))
    (x : V) : (added G J' x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (5 * err d) := by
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
  exact le.trans (add_le_add (load (i, x)) (step.cost i x))

end TotalColoring.Stages
