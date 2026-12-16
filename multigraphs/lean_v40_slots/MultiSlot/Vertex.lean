import MultiSlot.Placement
import MultiSlot.PairBuild
import MultiSlot.RowBuild

/-! A common choice of the vertex colors, together with the unused
multiplicities at paired cores. -/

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

def assignedAt (A : (G.spanning (G.keptEdges (P))).Painting (C))
    (B : (↥X.A ⊕ X.later.idx) → (C) → ℕ) (i : ↥X.A ⊕ X.later.idx) (v : V → (C)) : Prop :=
  ((P).opposite i = i →
    (∀ x ∈ (P).part i, ∀ y ∈ (P).part i, G.underlying.Adj x y → v x ≠ v y) ∧
    (∀ l, (((P).part i).filter fun x => v x = l).card ≤ 2) ∧
    (Ordinary.columns ((P).part i).card (fun l => A.coverage ((P).part i) l +
      (((P).part i).filter fun x => v x = l).card)).card ≤ ((P).part i).card) ∧
  ((P).opposite i ≠ i → ∀ l, (((P).part i).filter fun x => v x = l).card = B i l)

structure Chosen (A : (G.spanning (G.keptEdges (P))).Painting (C))
    (f : ↥((Z).exterior G D) → C) (v : V → (C)) (B U : (↥X.A ⊕ X.later.idx) → (C) → ℕ) :
    Prop where
  plan : ∀ i, X.targetPart c i → (P).opposite i ≠ i →
    planAt (P) A (X.excludeSlots c A f) i D charge (B i) (B ((P).opposite i))
      (U i) (U ((P).opposite i))
  used : ∀ i, X.targetPart c i → X.assignedAt c A B i v
  clear : ∀ i, X.targetPart c i → ∀ x ∈ (P).part i, v x ∉ forbidden G A f x
  proper : ∀ i j, X.targetPart c i → X.targetPart c j →
    ∀ x ∈ (P).part i, ∀ y ∈ (P).part j, x ≠ y →
      ∀ e ∈ G.keptEdges (P), G.Inc x e → G.Inc y e → v x ≠ v y

include concl reg sc late

set_option maxHeartbeats 3700000 in
theorem choose_vertices (pal : r+p = D+2) :
    ∃ v B U, X.Chosen c A f v B U := by
  have card : Fintype.card (C) = D+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  let _ : Nonempty (Fin r ⊕ Fin p) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B,U,pair⟩ := X.paired_plan c concl reg sc late pal
  have make (i : {i // X.targetPart c i}) :
      ∃ b : Row G.underlying ((P).part i.val) (X.excludeSlots c A f i.val) D charge,
        ∀ v, b.assigned v → X.assignedAt c A B i.val v := by
    by_cases fixed : (P).opposite i.val = i.val
    · obtain ⟨b,good⟩ := X.ordinary_plan c concl reg sc late pal i.val i.property fixed
      exact ⟨b,fun v hv => ⟨fun _ => good v hv,fun ne => (ne fixed).elim⟩⟩
    · obtain ⟨b,good⟩ := paired_row G.underlying (pair i.val i.property fixed).left
      exact ⟨b,fun v hv => ⟨fun eq => (fixed eq).elim,fun _ => good v hv⟩⟩
  choose b rule using make
  obtain ⟨v,hv,clear,proper⟩ := X.placed_rows c concl reg sc late b
  exact ⟨v,B,U,pair,fun i hi => rule ⟨i,hi⟩ v (hv _),clear,proper⟩

end
end MultiTotal.Graph.Extraction
