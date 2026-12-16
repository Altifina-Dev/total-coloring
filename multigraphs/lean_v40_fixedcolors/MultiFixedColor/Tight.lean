import MultiFixedColor.Support

/-! The tested part assignments meet the same support requirements
for every fixed multiplicity. -/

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

include concl reg sc late

set_option maxHeartbeats 4200000 in
theorem fixed_target_colors (pal : r+p = d+2) :
    ∃ v u, X.TargetColors c A f v u := by
  obtain ⟨v,B,U,chosen⟩ := X.fixed_choose_vertices c concl reg sc late pal
  obtain ⟨u,used⟩ := X.fixed_fill_targets c concl reg sc late chosen pal
  refine ⟨v,u,late.proper,
    X.fixed_chosen_exterior c chosen,X.fixed_chosen_proper c chosen,
    fun i hi x hx => ⟨X.fixed_chosen_free c chosen i hi x hx,(used i hi).1 x hx⟩,
    ?_,?_,X.fixed_paired_support c chosen used,X.fixed_missing_bound c concl reg sc late chosen used⟩
  · intro i hi x hx
    have card : Fintype.card (C) = d+2 := by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
    obtain ⟨eq,_⟩ := Slots.palette_size G (P) A reg card v u i x hx
      (X.fixed_chosen_free c chosen i hi x hx) ((used i hi).1 x hx)
    refine ⟨eq,?_⟩
    rw [eq]
    have sum := congrArg (Nat.cast : ℕ → ℝ) ((G.kept_degree (P) hx).trans (reg x))
    rw [Nat.cast_add] at sum
    have degree := (X.fixed_owner_geometry c concl reg sc.density sc.scale i hi).1 x hx
    linarith only [sum,degree]
  · intro i hi fixed l
    rw [X.fixed_support_size c chosen used i hi]
    exact ((used i hi).2.1 fixed).1 l

end
end MultiTotal.Graph.Extraction
