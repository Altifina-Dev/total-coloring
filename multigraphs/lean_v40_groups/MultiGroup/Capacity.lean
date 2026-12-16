import MultiGroup.Sizes
import MultiMain.Geometry
import MultiTotalNext.PadExtraction

/-! A representative receives every remaining incidence at a vertex
at once. The minimum retained degree in a small part bounds this
addition even when two names have the same endpoints. -/

namespace MultiTotal.Group

open Finset Graph Graph.Selection
open scoped Classical
noncomputable section

variable {d p w : ℕ} {θ₁ γ : ℝ}

theorem add_cap (dp : 0 < (d:ℝ)) (small : 400*θ₁ < γ) (pal : γ*d ≤ p)
    (h : (w:ℝ) ≤ 2*θ₁*d) : (w:ℝ) < p/200 := by
  linarith only [h,pal,mul_lt_mul_of_pos_right small dp]

theorem add_load {a : ℕ} (load : (a:ℝ) ≤ p/200) (cap : (w:ℝ) ≤ p/200) :
    ((a + w : ℕ) : ℝ) ≤ p/100 := by
  rw [Nat.cast_add]
  linarith only [load,cap]

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β g r a θ η : ℝ} (X : G.Extraction D n N J α r a β g)
    (c : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests c)
local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

theorem small_opposite (i : ↥X.A ⊕ X.later.idx) :
    X.smallPart c ((P).opposite i) ↔ X.smallPart c i := by
  rcases i with t | i
  · exact Iff.rfl
  change X.smallPart c (.inr (X.later.pair i)) ↔ X.smallPart c (.inr i)
  rw [X.smallPart_iff, X.smallPart_iff, X.later.pair_core]

theorem small_bounds (all : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*rate N n ≤ η) {i : ↥X.A ⊕ X.later.idx} (small : X.smallPart c i)
    {w : V → ℕ} (load : ∀ x ∈ (P).part i, w x ≤ (G.star (G.keptEdges (P)) x).card) :
    ((∑ x ∈ (P).part i, w x : ℕ) : ℝ) ≤ η*D^2 ∧
    ∀ x ∈ (P).part i, (w x : ℝ) ≤ 2*c.θ*D := by
  rcases i with t | i
  · exact False.elim small
  have eq : G.retainedPart (P) (.inr i) = (Z).retained G D i :=
    (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (X.later.tests c)) i
  have names (x : V) (hx : x ∈ (P).part (.inr i)) :
      (w x : ℝ) ≤ (D:ℝ) - (G.star ((Z).retained G D i) x).card := by
    rw [← eq, ← G.kept_missing (P) reg hx]
    exact Nat.cast_le.mpr (load x hx)
  constructor
  · rw [Nat.cast_sum]
    exact (sum_le_sum names).trans ((all.2.1 i).2.1.trans
      (mul_le_mul_of_nonneg_right cost (sq_nonneg _)))
  · intro x hx
    have low := ((all.2.1 i).2.2.2.1 small.1 small.2).2.2.2 x hx
    linarith only [low,names x hx]

theorem small_capacity (all : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*rate N n ≤ η) (tiny : 400*c.θ < γ) (pal : γ*D ≤ p)
    {i : ↥X.A ⊕ X.later.idx} (small : X.smallPart c i) {R : Finset E}
    (sub : R ⊆ G.keptEdges (P)) :
    ((∑ x ∈ (P).part i, (G.star R x).card : ℕ) : ℝ) ≤ η*D^2 ∧
    ∀ x ∈ (P).part i, ((G.star R x).card : ℝ) < p/200 := by
  have h := small_bounds X c all reg cost small (w := fun x => (G.star R x).card)
    (fun _ _ => card_le_card (filter_subset_filter _ sub))
  exact ⟨h.1,fun x hx => add_cap (Nat.cast_pos.mpr X.positive) tiny pal (h.2 x hx)⟩

end
end MultiTotal.Group
