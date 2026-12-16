import MultiInc.ContactPenalty
import MultiSurvive.Family

/-! The type at a later untested core is the index of the selected
piece. Neither side is enlarged or replaced. Its retained degree
gives the stronger load bound for that particular type. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Stage
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ}
    (X : G.Extraction D n N J α σ a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem typed_vertex (reg : ∀ x, G.deg x = D) (i : X.later.idx)
    (skip : ¬ (T).test i.val.1) (x : V) (hx : x ∈ (P).part (.inr i)) :
    ((G.star (G.keptEdges (P)) x).card:ℝ) ≤ α (X.later.data i.val.1).j * D := by
  have enlarged : x ∈ (Z).enlarged G D i := hx
  have low : (1-α (X.later.data i.val.1).j)*D ≤
      G.edgeTo ((Z).enlarged G D ((Z).paired i)) x :=
    X.later.untested_degree (T) i skip x enlarged
  rw [(Z).retained_degree X.bound X.positive enlarged] at low
  rw [G.kept_missing (P) reg hx,
    (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) i]
  linarith only [low]

theorem typed_density (reg : ∀ x, G.deg x = D) (i : X.later.idx)
    (skip : ¬ (T).test i.val.1) :
    ¬ Pick G (P) (X.smallPart c) D c.θ (.inr i) ∧
    density G (P) D (.inr i) ≤ ((N:ℝ)+2)*α (X.later.data i.val.1).j := by
  refine ⟨fun h => skip h.1.1,?_⟩
  let j := (X.later.data i.val.1).j
  have dp := X.positive
  obtain ⟨x,hx⟩ := card_pos.mp ((X.later.data i.val.1).positive i.val.2)
  have nn : 0 ≤ α j*D :=
    (Nat.cast_nonneg _).trans (X.typed_vertex c reg i skip x ((Z).old_sub G D i hx))
  have size : (((P).part (.inr i)).card:ℝ) ≤ ((N:ℝ)+2)*D :=
    X.later.expanded_size (T) X.bound dp (small_rate c) i
  rw [density,div_le_iff₀ (by positivity : 0 < (D:ℝ)^2),partLoad,Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ (P).part (.inr i), α j*D := sum_le_sum (X.typed_vertex c reg i skip)
    _ = (((P).part (.inr i)).card:ℝ) * (α j*D) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (((N:ℝ)+2)*D) * (α j*D) := mul_le_mul_of_nonneg_right size nn
    _ = ((N:ℝ)+2)*α j*D^2 := by ring

variable {p r : ℕ} {γ₁ η : ℝ} {q : ℕ → ℝ}

theorem typed_incidence (reg : ∀ x, G.deg x = D)
    {M M' : (G.spanning (G.keptEdges (P))).Painting (Fin r ⊕ Fin p)}
    (bounds : ContactEstimates G (P) M (Pick G (P) (X.smallPart c) D c.θ) D γ₁ η)
    (penalty : ∀ i l, M'.coverage ((P).part i) l ≤ M.coverage ((P).part i) l + 1)
    (gp : 0 < γ₁) (pal : D ≤ 2*r)
    (cost : ∀ j, 3 ≤ j → j ≤ J →
      2*((N:ℝ)+2)*α j*D + 3 + 3*(D:ℝ)^((7:ℝ)/8) + (D:ℝ)^((9:ℝ)/10)/γ₁ ≤ q j*D)
    (i : X.later.idx) (skip : ¬ (T).test i.val.1) (l : Fin r ⊕ Fin p) :
    (M'.coverage ((P).part (.inr i)) l:ℝ) ≤ q (X.later.data i.val.1).j*D := by
  obtain ⟨off,den⟩ := X.typed_density c reg i skip
  have len := (X.later.data i.val.1).typed.length
  have high := cost _ (len.1.trans len.2.1) (X.later.data i.val.1).index
  exact bounds.typed penalty gp X.positive pal off den (by rw [← mul_assoc 2]; exact high) l

/-- The paper chooses the per-color allowances before the degree
threshold, with a factor of one hundred between the two tolerances. -/
theorem type_cost {N D J : ℕ} {α q : ℕ → ℝ} {γ₁ : ℝ}
    (positive : ∀ j, 3 ≤ j → 0 < α j)
    (apart : ∀ j, 3 ≤ j → ((N:ℝ)+3)*α j < q j/100)
    (tail : ∀ j, 3 ≤ j → j ≤ J →
      3 + 3*(D:ℝ)^((7:ℝ)/8) + (D:ℝ)^((9:ℝ)/10)/γ₁ ≤ q j*D/2)
    (j : ℕ) (lo : 3 ≤ j) (hi : j ≤ J) :
    2*((N:ℝ)+2)*α j*D + 3 + 3*(D:ℝ)^((7:ℝ)/8) + (D:ℝ)^((9:ℝ)/10)/γ₁ ≤ q j*D := by
  have ap := positive j lo
  have low : 0 < ((N:ℝ)+3)*α j := by positivity
  have width : 2*((N:ℝ)+2)*α j ≤ q j/2 := by linarith only [apart j lo,ap,low]
  linarith only [mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α := ℝ) D),tail j lo hi]

end
end MultiTotal.Graph.Extraction
