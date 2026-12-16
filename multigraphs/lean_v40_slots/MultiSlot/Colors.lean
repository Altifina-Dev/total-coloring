import MultiSlot.Vertex

/-! The vertex colors differ on every edge between target parts.
For a retained edge the two endpoint indices must be opposite. -/

namespace MultiTotal.Slots

open Finset TotalColoring.Host
open scoped Classical

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)

theorem other_index {i j : I} {x y : V} {e : E}
    (hx : x ∈ P.part i) (hy : y ∈ P.part j) (ne : x ≠ y)
    (left : G.Inc x e) (right : G.Inc y e) (out : e ∉ G.keptEdges P) :
    j = P.opposite i := by
  obtain ⟨k,hk⟩ : ∃ k, e ∈ G.retainedPart P k := by
    by_contra! h
    exact out (mem_filter.mpr ⟨mem_univ _,h⟩)
  have both : (x ∈ P.part k ∧ y ∈ P.part (P.opposite k)) ∨
      (y ∈ P.part k ∧ x ∈ P.part (P.opposite k)) := by
    have := (mem_filter.mp hk).2
    grind [Graph.Inc]
  rcases both with ⟨a,b⟩ | ⟨a,b⟩
  · rw [P.unique hx a,P.unique hy b]
  · rw [P.unique hx b,P.unique hy a,P.inv]

end MultiTotal.Slots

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

variable {B U : (↥X.A ⊕ X.later.idx) → (Fin r ⊕ Fin p) → ℕ} {v : V → Fin r ⊕ Fin p}
    (chosen : X.Chosen c A f v B U)

include chosen

theorem chosen_free (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
    (x : V) (hx : x ∈ (P).part i) : ¬A.hit (v x) x :=
  fun hit => chosen.clear i hi x hx ((Owners.mem_forbidden G A f).mpr (.inl hit))

theorem chosen_exterior (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
    (x : V) (hx : x ∈ (P).part i) (y : ↥((Z).exterior G D))
    (adj : G.underlying.Adj x y.val) : v x ≠ f y :=
  fun eq => chosen.clear i hi x hx ((Owners.mem_forbidden G A f).mpr (.inr ⟨y,eq.symm,adj⟩))

set_option maxHeartbeats 2400000 in
theorem chosen_proper (i j : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
    (hj : X.targetPart c j) (x : V) (hx : x ∈ (P).part i)
    (y : V) (hy : y ∈ (P).part j) (adj : G.underlying.Adj x y) : v x ≠ v y := by
  obtain ⟨ne,e,left,right⟩ := adj
  by_cases he : e ∈ G.keptEdges (P)
  · exact chosen.proper i j hi hj x hx y hy ne e he left right
  have eq := Slots.other_index G (P) hx hy ne left right he
  subst j
  by_cases fixed : (P).opposite i = i
  · rw [fixed] at hy
    exact ((chosen.used i hi).1 fixed).1 x hx y hy ⟨ne,e,left,right⟩
  have other : (P).opposite ((P).opposite i) ≠ (P).opposite i := by
    rw [(P).inv]
    exact Ne.symm fixed
  intro same
  have count (k) (hk : X.targetPart c k) (pair : (P).opposite k ≠ k)
      (w) (hw : w ∈ (P).part k) (eq : v w = v x) : 0 < B k (v x) := by
    rw [← (chosen.used k hk).2 pair]
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,eq⟩⟩
  exact ((chosen.plan i hi fixed).apart (v x)).elim
    (count i hi fixed x hx rfl).ne' (count _ hj other y hy same.symm).ne'

end
end MultiTotal.Graph.Extraction
