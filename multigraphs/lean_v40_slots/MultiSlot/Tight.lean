import MultiSlot.Support

/-! Theorem 5.7 on the extraction and the painting of Theorem 5.6. -/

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

/-- The functions v and u are used on the target parts. The function
f labels the exterior. Values of v and u elsewhere are immaterial. -/
structure TargetColors (A : (G.spanning (G.keptEdges (P))).Painting (C))
    (f : ↥((Z).exterior G D) → C) (v u : V → (C)) : Prop where
  exterior : ∀ x y : ↥((Z).exterior G D), G.underlying.Adj x.val y.val → f x ≠ f y
  between : ∀ i, X.targetPart c i → ∀ x ∈ (P).part i,
    ∀ y : ↥((Z).exterior G D), G.underlying.Adj x y.val → v x ≠ f y
  proper : ∀ i j, X.targetPart c i → X.targetPart c j →
    ∀ x ∈ (P).part i, ∀ y ∈ (P).part j, G.underlying.Adj x y → v x ≠ v y
  available : ∀ i, X.targetPart c i → ∀ x ∈ (P).part i,
    ¬A.hit (v x) x ∧ ¬A.hit (u x) x ∧ v x ≠ u x
  sizes : ∀ i, X.targetPart c i → ∀ x ∈ (P).part i,
    (Slots.palette A v u x).card = (G.star (G.retainedPart (P) i) x).card ∧
    ((D:ℝ)+2) - (Slots.palette A v u x).card ≤ a*D+2
  ordinary : ∀ i, X.targetPart c i → (P).opposite i = i → ∀ l,
    Even ((((P).part i).filter fun x => l ∈ Slots.palette A v u x).card)
  paired : ∀ i, X.targetPart c i → (P).opposite i ≠ i → ∀ l,
    (((P).part i).filter fun x => l ∈ Slots.palette A v u x).card =
      (((P).part ((P).opposite i)).filter fun x => l ∈ Slots.palette A v u x).card
  missing : ∀ i, X.targetPart c i → ∀ l,
    ((((P).part i).filter fun x => l ∉ Slots.palette A v u x).card:ℝ) ≤
      if (P).opposite i = i ∧ ¬X.smallPart c i then 102*z*D else 3*z*D

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)

include concl reg sc late

set_option maxHeartbeats 4200000 in
theorem target_colors (pal : r+p = D+2) :
    ∃ v u, X.TargetColors c A f v u := by
  obtain ⟨v,B,U,chosen⟩ := X.choose_vertices c concl reg sc late pal
  obtain ⟨u,used⟩ := X.fill_targets c concl reg sc late chosen pal
  refine ⟨v,u,fun x y adj => late.proper x y ⟨x.property,y.property,adj.ne,.inl adj⟩,
    X.chosen_exterior c chosen,X.chosen_proper c chosen,
    fun i hi x hx => ⟨X.chosen_free c chosen i hi x hx,(used i hi).1 x hx⟩,
    ?_,?_,X.paired_support c chosen used,X.missing_bound c concl reg sc late chosen used⟩
  · intro i hi x hx
    have card : Fintype.card (C) = D+2 := by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
    obtain ⟨eq,_⟩ := Slots.palette_size G (P) A reg card v u i x hx
      (X.chosen_free c chosen i hi x hx) ((used i hi).1 x hx)
    refine ⟨eq,?_⟩
    rw [eq]
    have sum := congrArg (Nat.cast : ℕ → ℝ) ((G.kept_degree (P) hx).trans (reg x))
    rw [Nat.cast_add] at sum
    have degree := (X.owner_geometry c concl reg sc.density sc.spread i hi).1 x hx
    linarith only [sum,degree]
  · intro i hi fixed l
    rw [X.support_size c chosen used i hi]
    exact ((used i hi).2.1 fixed).1 l

end
end MultiTotal.Graph.Extraction
