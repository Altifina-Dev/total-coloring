import MultiType.Filled

/-! Row and column estimates in the indexing of the retained parts. -/

namespace MultiTotal.Assemble

open Finset TotalColoring.Host
open scoped Classical

variable {V E I C : Type} [Fintype E] [DecidableEq C]

structure Bounds (G : Graph V E) (H : Parts I V) (i : I) (D : ℕ)
    (F : V → Finset C) (row col : ℝ) : Prop where
  sizes : ∀ x ∈ H.part i, (F x).card = (G.star (G.retainedPart H i) x).card
  rows : ∀ x ∈ H.part i, ((D:ℝ)+2) - (F x).card ≤ row
  even : H.opposite i = i → ∀ c, Even ((H.part i).filter fun x => c ∈ F x).card
  balance : H.opposite i ≠ i → ∀ c, ((H.part i).filter fun x => c ∈ F x).card =
    ((H.part (H.opposite i)).filter fun x => c ∈ F x).card
  missing : ∀ c, (((H.part i).filter fun x => c ∉ F x).card:ℝ) ≤ col

end MultiTotal.Assemble

namespace MultiTotal.Graph.Extraction

open Finset Selection Assemble TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "η" => 3*Selection.rate N n
local notation "C" => Fin r ⊕ Fin p


variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}
    {v u : V → (Fin r ⊕ Fin p)}
    (all : X.AllColors c q A f v u)

include all

theorem target_bounds (zp : 0 < z)
    (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i) :
    Bounds G (P) i D (Slots.palette A v u) (a*D+2) (102*z*D) := by
  refine ⟨fun x hx => (all.target.sizes i hi x hx).1,
    fun x hx => (all.target.sizes i hi x hx).2,
    all.target.ordinary i hi,all.target.paired i hi,fun l => ?_⟩
  apply (all.target.missing i hi l).trans
  split
  · exact le_rfl
  · linarith only [show 0 ≤ z*D by positivity]

theorem type_bounds (i : X.later.idx) (skip : ¬(T).test i.val.1) :
    Bounds G (P) (.inr i) D (Slots.palette A v u) (α (X.later.data i.val.1).j*D+2)
      (q (X.later.data i.val.1).j*D+MultiTotal.Typed.limit N (z^2)) := by
  have h := all.typed i skip
  exact ⟨fun x hx => (all.sizes i skip x hx).1,
    fun x hx => (all.sizes i skip x hx).2,h.ordinary,h.paired,
    h.missing _ (mem_insert_self _ _)⟩

end
end MultiTotal.Graph.Extraction
