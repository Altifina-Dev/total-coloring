import MultiType.Regions

/-! Join the earlier colorings on their respective domains.
Replacing values off those domains preserves all slot properties. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Slots Stage MultiTotal.Typed TotalColoring.Host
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

def start (f : ↥((Z).exterior G D) → C) (v : V → (C)) (x : V) :=
  if hx : x ∈ (Z).exterior G D then f ⟨x,hx⟩ else v x

theorem start_exterior (x : V) (hx : x ∈ (Z).exterior G D) (v : V → (C)) :
    X.start c f v x = f ⟨x,hx⟩ := by simp [start,hx]

theorem start_part (i : ↥X.A ⊕ X.later.idx) {x : V} (hx : x ∈ (P).part i) (v : V → (C)) :
    X.start c f v x = v x := by
  have off : x ∉ (Z).exterior G D := fun h => (X.parts_exterior c x).mpr h i hx
  simp [start,off]

variable {v u : V → (Fin r ⊕ Fin p)} (target : X.TargetColors c A f v u)
include target

theorem start_proper (x : V) (hx : x ∉ (X.remaining c).biUnion (X.area c))
    (y : V) (hy : y ∉ (X.remaining c).biUnion (X.area c))
    (adj : G.underlying.Adj x y) : X.start c f v x ≠ X.start c f v y := by
  rcases X.covered_before c hx with ex|⟨i,hi,xi⟩ <;>
    rcases X.covered_before c hy with ey|⟨j,hj,yj⟩
  · rw [X.start_exterior c (f := f) x ex,X.start_exterior c (f := f) y ey]
    exact target.exterior _ _ adj
  · rw [X.start_exterior c (f := f) x ex,X.start_part c j yj]
    exact Ne.symm (target.between j hj y yj _ adj.symm)
  · rw [X.start_part c i xi,X.start_exterior c (f := f) y ey]
    exact target.between i hi x xi _ adj
  · rw [X.start_part c i xi,X.start_part c j yj]
    exact target.proper i j hi hj x xi y yj adj

set_option maxHeartbeats 2600000 in
theorem preserve {g w : V → (C)}
    (keep : ∀ i, X.targetPart c i → ∀ x ∈ (P).part i, g x = v x ∧ w x = u x) :
    X.TargetColors c A f g w := by
  have eq (i) (hi : X.targetPart c i) (x) (hx : x ∈ (P).part i) :
      Slots.palette A g w x = Slots.palette A v u x := by
    ext l
    simp only [mem_palette,(keep i hi x hx).1,(keep i hi x hx).2]
  have support (i) (hi : X.targetPart c i) (l : C) :
      ((P).part i).filter (fun x => l ∈ Slots.palette A g w x) =
        ((P).part i).filter (fun x => l ∈ Slots.palette A v u x) :=
    filter_congr fun x hx => by rw [eq i hi x hx]
  refine ⟨target.exterior,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi x hx
    rw [(keep i hi x hx).1]
    exact target.between i hi x hx
  · intro i j hi hj x hx y hy
    rw [(keep i hi x hx).1,(keep j hj y hy).1]
    exact target.proper i j hi hj x hx y hy
  · intro i hi x hx
    rw [(keep i hi x hx).1,(keep i hi x hx).2]
    exact target.available i hi x hx
  · intro i hi x hx
    rw [eq i hi x hx]
    exact target.sizes i hi x hx
  · intro i hi fixed l
    rw [support i hi]
    exact target.ordinary i hi fixed l
  · intro i hi pair l
    rw [support i hi,support _ (X.target_opposite c i hi)]
    exact target.paired i hi pair l
  · intro i hi l
    have same : ((P).part i).filter (fun x => l ∉ Slots.palette A g w x) =
        ((P).part i).filter (fun x => l ∉ Slots.palette A v u x) :=
      filter_congr fun x hx => by rw [eq i hi x hx]
    rw [same]
    exact target.missing i hi l

end
end MultiTotal.Graph.Extraction
