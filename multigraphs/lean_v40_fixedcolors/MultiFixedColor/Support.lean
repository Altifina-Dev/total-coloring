import MultiFixedColor.Fill

/-! Omissions by color and agreement between the opposite supports. -/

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

variable {B U : (↥X.A ⊕ X.later.idx) → (Fin r ⊕ Fin p) → ℕ} {v : V → Fin r ⊕ Fin p}
    (chosen : X.FixedChosen c t A f v B U)
variable {u : V → Fin r ⊕ Fin p}
    (used : ∀ i, X.targetPart c i → X.filled c A v u U i)
include chosen used

theorem fixed_support_size (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i) (l : C) :
    (((P).part i).filter fun x => l ∈ Slots.palette A v u x).card =
      ((P).part i).card - X.omitted c A v u i l :=
  support_palette A _ _ _ (X.fixed_chosen_free c chosen i hi) (used i hi).1 l

theorem fixed_paired_support (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
    (pair : (P).opposite i ≠ i) (l : C) :
    (((P).part i).filter fun x => l ∈ Slots.palette A v u x).card =
      (((P).part ((P).opposite i)).filter fun x => l ∈ Slots.palette A v u x).card := by
  have hj := X.target_opposite c i hi
  have other : (P).opposite ((P).opposite i) ≠ (P).opposite i := by
    rw [(P).inv]
    exact pair.symm
  have h := (chosen.plan i hi pair).balance l
  unfold Graph.Painting.offset difference at h
  rw [X.fixed_support_size c chosen used i hi,X.fixed_support_size c chosen used _ hj,omitted,omitted,
    (chosen.used i hi).2 pair,(used i hi).2.2 pair,(chosen.used _ hj).2 other,
    (used _ hj).2.2 other]
  omega

theorem fixed_missing_count (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i) (l : C) :
    (((P).part i).filter fun x => l ∉ Slots.palette A v u x).card = X.omitted c A v u i l := by
  have le : X.omitted c A v u i l ≤ ((P).part i).card :=
    support_bound A _ _ _ (X.fixed_chosen_free c chosen i hi) (used i hi).1 l
  have count := card_filter_add_card_filter_not (s := (P).part i)
    (p := fun x => l ∈ Slots.palette A v u x)
  rw [X.fixed_support_size c chosen used i hi] at count
  omega

include concl reg sc late

set_option maxHeartbeats 2600000 in
theorem fixed_missing_bound (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i) (l : C) :
    ((((P).part i).filter fun x => l ∉ Slots.palette A v u x).card:ℝ) ≤
      if (P).opposite i = i ∧ ¬X.smallPart c i then 102*w*d else 3*w*d := by
  rw [X.fixed_missing_count c chosen used i hi,omitted,Nat.cast_add,Nat.cast_add]
  by_cases fixed : (P).opposite i = i
  · have vertex := (Nat.cast_le (α := ℝ)).mpr (((chosen.used i hi).1 fixed).2.1 l)
    have spare := (Nat.cast_le (α := ℝ)).mpr (((used i hi).2.1 fixed).2 l)
    push_cast at vertex spare
    split
    · linarith only [X.fixed_slot_hits c concl reg sc late i hi l,sc.many,vertex,spare,
        Nat.cast_nonneg (α := ℝ) charge]
    · rename_i h
      have sm : X.smallPart c i := of_not_not fun ns => h ⟨fixed,ns⟩
      linarith only [X.fixed_slot_few c concl reg sc late i hi (.inr sm) l,sc.many,vertex,spare,
        Nat.cast_nonneg (α := ℝ) charge]
  · have plan := (chosen.plan i hi fixed).left
    rw [ite_eq_right (fun h => fixed h.1),(chosen.used i hi).2 fixed,(used i hi).2.2 fixed]
    have vertex := (Nat.cast_le (α := ℝ)).mpr (plan.vcap l)
    have spare := (Nat.cast_le (α := ℝ)).mpr (plan.ucap l)
    push_cast at vertex spare
    linarith only [X.fixed_slot_few c concl reg sc late i hi (.inl fixed) l,sc.many,vertex,spare]

end
end MultiTotal.Graph.Extraction
