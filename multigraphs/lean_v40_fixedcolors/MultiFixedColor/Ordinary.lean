import MultiFixedColor.Setting

/-! Ordinary rows after the multiplicity-dependent exclusions. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N J μ j r p k : ℕ} {α q : ℕ → ℝ} {β γ w a b η z θ₁ θ₂ κ δ ν t ε : ℝ}
    (X : G.Extraction d n N J α w a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

open Owners Slots

local notation "η₀" => 3*Selection.rate N n

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G d) → Fin r ⊕ Fin p}

variable (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = d)
    (sc : FixedColor.RowScale d p a w t c.lam c.ρ ν c.θ θ₂ (3*Selection.rate N n))
    (late : X.FixedColors c p r t θ₂ ν q A f)

include concl in
theorem fixed_target_room (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i) : ((P).part i).card ≤ 2*(d+2) := by
  have high := (X.fixed_slot_size c concl i ht).2
  exact_mod_cast (show (((P).part i).card:ℝ) ≤ 2*((d:ℝ)+2) by
    linarith only [high,Nat.cast_nonneg (α := ℝ) d])

include concl reg sc late

set_option maxHeartbeats 2800000 in
theorem fixed_ordinary_plan (pal : r+p = d+2) (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i)
    (fixed : (P).opposite i = i) :
    ∃ row : Row G.underlying ((P).part i) (X.fixedExcluded c t A f i) d charge,
      ∀ v, row.assigned v →
        (∀ x ∈ (P).part i, ∀ y ∈ (P).part i, G.underlying.Adj x y → v x ≠ v y) ∧
        (∀ l, (((P).part i).filter fun x => v x = l).card ≤ 2) ∧
        (Ordinary.columns ((P).part i).card (fun l => A.coverage ((P).part i) l +
          (((P).part i).filter fun x => v x = l).card)).card ≤ ((P).part i).card := by
  let S := (P).part i
  let F := X.fixedExcluded c t A f i
  let H := Ordinary.columns S.card (A.coverage S)
  have size : Fintype.card (C) = d+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  obtain ⟨cap,high⟩ := late.ordinary i fixed
  have le : (F.card:ℝ) ≤ FixedColor.cost (η₀) t*d := X.fixed_excluded_size c concl reg sc i
  have sub : (univ \ F).card = d+2-F.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,size]
  have budget : min S.card (d+2) ≤ (univ \ F).card ∧ H.card ≤ 2*(H \ F).card := by
    by_cases non : F.Nonempty
    · obtain ⟨sm,vis⟩ := X.fixed_excluded_visible c i non
      have low : 2*FixedColor.cost (η₀) t*d ≤ (H.card:ℝ) :=
        sc.wide.trans (high sm vis)
      have lost : 2*F.card ≤ H.card := by
        exact_mod_cast (show 2*(F.card:ℝ) ≤ (H.card:ℝ) by linarith only [low,le])
      have fits : S.card + F.card ≤ d := by
        have order : (S.card:ℝ) ≤ (1-c.ρ/2)*d := X.fixed_small_upper c concl i sm
        exact_mod_cast (show (S.card:ℝ) + F.card ≤ d by
          linarith only [order,le,mul_le_mul_of_nonneg_right sc.space (Nat.cast_nonneg (α := ℝ) d)])
      have rest := le_card_sdiff F H
      omega
    · have eq := not_nonempty_iff_eq_empty.mp non
      rw [eq,sdiff_empty,sdiff_empty,card_univ,size]
      exact ⟨min_le_right _ _,by omega⟩
  have degree (x) : G.underlying.degree x ≤ d := (G.degree_underlying_le x).trans_eq (reg x)
  obtain ⟨plan⟩ := Ordinary.plan G.underlying S H F size degree (X.fixed_target_room c concl i ht)
    budget.1 budget.2 cap
  exact ordinary_row G.underlying charge_large (A.coverage S) plan

end
end MultiTotal.Graph.Extraction
