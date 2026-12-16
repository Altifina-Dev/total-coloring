import MultiSurvive.Family
import MultiDivision.Ordinary

/-! A target is a tight or small part. If an ordinary target was
not selected for replacement, its order already suffices and it
cannot be an exposed small part. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Stage
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a θ : ℝ} (X : G.Extraction D n N J α r a β γ)
    (c : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests c)
local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

theorem ordinary_other (concl : X.Conclusions c θ) (large : 4 ≤ D)
    {i : ↥X.A ⊕ X.later.idx} (fixed : (P).opposite i = i)
    (target : (P).part i ∈ (Z).targets G D X.A)
    (other : ¬ Pick G (P) (X.smallPart c) D c.θ i) :
    D+2 ≤ 2*((P).part i).card ∧ ¬ (X.smallPart c i ∧ Visible G (P) D i) := by
  have tight (h : |(((P).part i).card:ℝ) - D| ≤ 2*c.ρ*D) :
      D+2 ≤ 2*((P).part i).card := by
    have d : (4:ℝ) ≤ D := by exact_mod_cast large
    have le : (D:ℝ)+2 ≤ 2*((P).part i).card := by
      linarith only [d,(abs_le.mp h).1,
        mul_le_mul_of_nonneg_right c.width (Nat.cast_nonneg (α := ℝ) D)]
    exact_mod_cast le
  refine ⟨?_,fun h => other ⟨h.1,.inl ⟨fixed,.inr h.2⟩⟩⟩
  rcases ((Z).mem_targets.mp target) with first | ⟨j,test,eq⟩
  · exact tight (concl.1 _ first).1
  by_cases high : (Z).tight j
  · apply tight
    rw [← eq]
    exact ((concl.2.1 j).2.2.1 test high).1
  have low := ((concl.2.1 j).2.2.2.1 test high).1
  have pos : 0 < (((Z).enlarged G D j).card:ℝ) :=
    lt_of_lt_of_le (by have := X.positive; positivity) low
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have same : i = .inr j :=
    (P).unique (show x ∈ (P).part i by rw [← eq]; exact hx) hx
  have small : X.smallPart c i := by
    rw [same]
    exact ⟨test,high⟩
  exact le_of_not_gt fun short => other ⟨small,.inl ⟨fixed,.inl short⟩⟩

end MultiTotal.Graph.Extraction
