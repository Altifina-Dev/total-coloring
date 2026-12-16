import MultiSlot.Setting
import MultiSlot.PairedGeometry

/-! The 101 and 2 incidence bounds used at the unused-color step.
The stronger bound applies at every paired part and at all small parts. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Owners Slots Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "η" => 3*Selection.rate N n
local notation "C" => Fin r ⊕ Fin p

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)

include concl reg sc late

theorem slot_hits (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i) (l : C) :
    (A.coverage ((P).part i) l:ℝ) ≤ 101*z*D := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr X.positive : 0 < (D:ℝ))
  have bound := (X.owner_geometry c concl reg sc.density sc.spread i ht).2.1
  linarith only [X.slot_incidence c sc late i l,bound]

theorem slot_few (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i)
    (other : (P).opposite i ≠ i ∨ X.smallPart c i) (l : C) :
    (A.coverage ((P).part i) l:ℝ) ≤ 2*z*D := by
  have bound : (Group.incidences G (G.keptEdges (P)) ((P).part i):ℝ) ≤ z*D^2 := by
    rcases other with pair|sm
    · exact (X.paired_mass c concl reg i ht pair).trans
        (mul_le_mul_of_nonneg_right sc.thin (sq_nonneg _))
    exact X.small_mass c concl reg sc.thin i sm
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr X.positive : 0 < (D:ℝ))
  linarith only [X.slot_incidence c sc late i l,bound]

end
end MultiTotal.Graph.Extraction
