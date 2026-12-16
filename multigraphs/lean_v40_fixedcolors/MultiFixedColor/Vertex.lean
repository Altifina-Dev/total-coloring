import MultiFixedColor.Joint
import MultiFixedColor.Ordinary
import MultiFixedColor.Placement

/-! Common placement and properness on the tested parts. -/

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

structure FixedChosen (t : ℝ) (A : (G.spanning (G.keptEdges (P))).Painting (C))
    (f : ↥((Z).exterior G d) → C) (v : V → (C)) (B U : (↥X.A ⊕ X.later.idx) → (C) → ℕ) :
    Prop where
  plan : ∀ i, X.targetPart c i → (P).opposite i ≠ i →
    FixedColor.planAt (P) A (X.fixedExcluded c t A f) i d charge t (B i) (B ((P).opposite i))
      (U i) (U ((P).opposite i))
  used : ∀ i, X.targetPart c i → X.assignedAt c A B i v
  clear : ∀ i, X.targetPart c i → ∀ x ∈ (P).part i, v x ∉ forbidden G A f x
  proper : ∀ i j, X.targetPart c i → X.targetPart c j →
    ∀ x ∈ (P).part i, ∀ y ∈ (P).part j, x ≠ y →
      ∀ e ∈ G.keptEdges (P), G.Inc x e → G.Inc y e → v x ≠ v y

include concl reg sc late

set_option maxHeartbeats 3700000 in
theorem fixed_choose_vertices (pal : r+p = d+2) :
    ∃ v B U, X.FixedChosen c t A f v B U := by
  have card : Fintype.card (C) = d+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  let _ : Nonempty (Fin r ⊕ Fin p) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B,U,pair⟩ := X.fixed_paired_plan c concl reg sc late pal
  have make (i : {i // X.targetPart c i}) :
      ∃ b : Row G.underlying ((P).part i.val) (X.fixedExcluded c t A f i.val) d charge,
        ∀ v, b.assigned v → X.assignedAt c A B i.val v := by
    by_cases fixed : (P).opposite i.val = i.val
    · obtain ⟨b,good⟩ := X.fixed_ordinary_plan c concl reg sc late pal i.val i.property fixed
      exact ⟨b,fun v hv => ⟨fun _ => good v hv,fun ne => (ne fixed).elim⟩⟩
    · obtain ⟨b,good⟩ := FixedColor.paired_row G.underlying (pair i.val i.property fixed).left
      exact ⟨b,fun v hv => ⟨fun eq => (fixed eq).elim,fun _ => good v hv⟩⟩
  choose b rule using make
  obtain ⟨v,hv,clear,proper⟩ := X.fixed_placed_rows c concl reg sc late b
  exact ⟨v,B,U,pair,fun i hi => rule ⟨i,hi⟩ v (hv _),clear,proper⟩

omit concl reg sc late

variable {B U : (↥X.A ⊕ X.later.idx) → (Fin r ⊕ Fin p) → ℕ} {v : V → Fin r ⊕ Fin p}
    (chosen : X.FixedChosen c t A f v B U)

include chosen

theorem fixed_chosen_free (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
    (x : V) (hx : x ∈ (P).part i) : ¬A.hit (v x) x :=
  fun hit => chosen.clear i hi x hx ((Owners.mem_forbidden G A f).mpr (.inl hit))

theorem fixed_chosen_exterior (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
    (x : V) (hx : x ∈ (P).part i) (y : ↥((Z).exterior G d))
    (adj : G.underlying.Adj x y.val) : v x ≠ f y :=
  fun eq => chosen.clear i hi x hx ((Owners.mem_forbidden G A f).mpr (.inr ⟨y,eq.symm,adj⟩))

set_option maxHeartbeats 2400000 in
theorem fixed_chosen_proper (i j : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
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
