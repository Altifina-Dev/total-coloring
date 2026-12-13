import TotalColoring.StagesOriginal
import TotalColoring.RestoreScalePowers

/-! A selected or reserved neighbor in a designated row is either
an original neighbor or one of the additions charged at this vertex.
The two families are disjoint. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

variable {V K : Type} [Fintype V] [DecidableEq V] {d N n r : ℕ} {γ L : ℝ}
    {G R : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel R.Adj]
    {T A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}
    {J : Fin r → SimpleGraph V} {a w : V → ℕ}

theorem Original.incidence (h : Original G R T A Y Z U X J a w d N n γ L) (sub : R ≤ G)
    (W : V → Finset V) (x : V) :
    (((selected J).neighborFinset x ∩ W x).card : ℝ) + (R.neighborFinset x ∩ W x).card ≤
      (G.neighborFinset x ∩ W x).card + n * (5 * err d) := by
  let S := (selected J).neighborFinset x ∩ W x
  let B := R.neighborFinset x ∩ W x
  have dis : Disjoint S B := by
    refine disjoint_left.mpr ?_
    intro y hs hb
    obtain ⟨i, e⟩ := ((selected J).mem_neighborFinset x y).mp (mem_inter.mp hs).1
    exact SimpleGraph.disjoint_left.mp (h.avoid i) x y
      ((R.mem_neighborFinset x y).mp (mem_inter.mp hb).1) e
  have cover : S ∪ B ⊆ (G.neighborFinset x ∩ W x) ∪
      ((selected J).neighborFinset x \ G.neighborFinset x) := by
    intro y hy
    rcases mem_union.mp hy with hs | hb
    · obtain ⟨used, hit⟩ := mem_inter.mp hs
      by_cases orig : y ∈ G.neighborFinset x
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨orig, hit⟩))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨used, orig⟩))
    · obtain ⟨used, hit⟩ := mem_inter.mp hb
      exact mem_union.mpr (.inl (mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr
        (sub ((R.mem_neighborFinset x y).mp used)), hit⟩))
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at count
  have bound := Nat.cast_le (α := ℝ) |>.mpr count
  rw [Nat.cast_add, Nat.cast_add] at bound
  exact bound.trans (add_le_add le_rfl (h.load x))

theorem incidence_scale :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n : ℕ, (n : ℝ) ≤ 3 * (Real.log d) ^ 6 →
      n * (5 * err d) ≤ Restore.allowance d := by
  obtain ⟨D, ready⟩ := scale_powers 2 le_rfl
  refine ⟨D, ?_⟩
  intro d hd n count
  obtain ⟨_, one, _, _, _, total⟩ := ready d hd
  have en := zero_le_one.trans one
  unfold Restore.allowance
  linarith only [total, en, mul_le_mul_of_nonneg_right count en,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) en]

theorem Original.incidence_allowance (h : Original G R T A Y Z U X J a w d N n γ L)
    (sub : R ≤ G) (W : V → Finset V) (x : V) (budget : n * (5 * err d) ≤ Restore.allowance d) :
    (((selected J).neighborFinset x ∩ W x).card : ℝ) + (R.neighborFinset x ∩ W x).card ≤
      (G.neighborFinset x ∩ W x).card + Restore.allowance d :=
  (h.incidence sub W x).trans (add_le_add le_rfl budget)

end TotalColoring.Stages
