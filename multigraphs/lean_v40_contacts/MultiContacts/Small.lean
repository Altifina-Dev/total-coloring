import MultiSurvive.Small
import MultiTotalNext.FirstProposition

/-! Specialize the part estimates of Proposition 14.1 to all tested
small parts, whether grouped or padded. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] [Fintype V] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a θ : ℝ} (X : G.Extraction D n N J α r a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem fixed_small_bounds {η : ℝ} (concl : X.later.FixedPartBounds c (T) a θ)
    (scale : 3*Selection.rate N n ≤ η) (reg : ∀ x, G.deg x = D) :
    G.SmallBounds (P) (X.smallPart c) D c.θ η := by
  have kept (i : X.later.idx) (x : V) (hx : x ∈ (P).part (.inr i)) :
      ((G.star (G.keptEdges (P)) x).card:ℝ) =
        (D:ℝ) - (G.star ((Z).retained G D i) x).card := by
    rw [G.kept_missing (P) reg hx,
      (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) i]
  have low (i : X.later.idx) (hi : X.smallPart c (.inr i)) :=
    (concl i).2.2.2.2.2.2.2.1 hi.1 hi.2
  constructor
  · rintro (s | i) hi
    · exact False.elim hi
    · change (T).test (X.later.pair i).val.1 ∧ ¬ (T).tight (X.later.pair i).val.1
      rw [X.later.pair_core]
      exact hi
  · rintro (s | i) hi
    · exact False.elim hi
    · have rho : 0 ≤ c.ρ :=
        (show 0 ≤ 4*Selection.rate N n by unfold Selection.rate; positivity).trans
          (c.scale.trans c.spread)
      apply Nat.cast_le (α := ℝ) |>.mp
      change (((Z).enlarged G D i).card:ℝ) ≤ D
      linarith only [(low i hi).1,mul_nonneg rho (Nat.cast_nonneg (α := ℝ) D)]
  · rintro (s | i) hi x hx
    · exact False.elim hi
    · rw [kept i x hx]
      linarith only [(low i hi).2.2 x hx]
  · rintro (s | i) hi
    · exact False.elim hi
    · rw [sum_congr rfl (kept i)]
      exact (concl i).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right scale (by positivity))
  · rintro (s | i) hi x hx
    · exact False.elim hi
    · exact (low i hi).2.1 x (((Z).hostParts_exterior X.bound X.positive X.first
        (X.later.host_away (T)) (X.later.host_exterior (T)) x).mp hx)

end
end MultiTotal.Graph.Extraction
