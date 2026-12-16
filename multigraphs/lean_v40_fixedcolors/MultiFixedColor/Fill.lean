import MultiFixedColor.Vertex

/-! Hall placement of the unused colors. -/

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

include concl reg sc late chosen

set_option maxHeartbeats 3200000 in
theorem fixed_fill_part (card : Fintype.card (C) = d+2)
    (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i) :
    ∃ u, X.filled c A v u U i := by
  let _ : Nonempty (Fin r ⊕ Fin p) := Fintype.card_pos_iff.mp (by omega)
  have degree := (X.fixed_owner_geometry c concl reg sc.density sc.scale i hi).1
  have free := X.fixed_chosen_free c chosen i hi
  by_cases fixed : (P).opposite i = i
  · have room := X.fixed_target_room c concl i hi
    rw [← card] at room
    have low := (X.fixed_slot_size c concl i hi).1
    obtain ⟨_,cap,fit⟩ := (chosen.used i hi).1 fixed
    obtain ⟨u,ok,parity,size⟩ := FixedColor.ordinary_unused A ((P).part i) v sc free degree room low
      (X.fixed_slot_hits c concl reg sc late i hi) cap fit (Slots.ordinary_total G (P) A reg card i fixed v free)
    exact ⟨u,ok,fun _ => ⟨parity,size⟩,fun ne => (ne fixed).elim⟩
  · obtain ⟨u,ok,count⟩ := FixedColor.paired_unused A ((P).part i) v sc degree
      (chosen.plan i hi fixed).left (X.fixed_slot_few c concl reg sc late i hi (.inl fixed))
      ((chosen.used i hi).2 fixed)
    exact ⟨u,ok,fun eq => (fixed eq).elim,fun _ => count⟩

set_option maxHeartbeats 2600000 in
theorem fixed_fill_targets (pal : r+p = d+2) :
    ∃ u, ∀ i, X.targetPart c i → X.filled c A v u U i := by
  have card : Fintype.card (C) = d+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  let _ : Nonempty (Fin r ⊕ Fin p) := Fintype.card_pos_iff.mp (by omega)
  choose! w rule using X.fixed_fill_part c concl reg sc late chosen card
  let u (x : V) := if hx : ∃ i, x ∈ (P).part i then w (Classical.choose hx) x else v x
  refine ⟨u,fun i hi => ?_⟩
  have eq (x) (hx : x ∈ (P).part i) : u x = w i x := by
    have hex : ∃ j, x ∈ (P).part j := ⟨i,hx⟩
    unfold u
    rw [dite_eq_left hex,(P).unique (Classical.choose_spec hex) hx]
  have same (l : C) : ((P).part i).filter (fun x => u x = l) =
      ((P).part i).filter (fun x => w i x = l) :=
    filter_congr (fun x hx => by rw [eq x hx])
  obtain ⟨ok,ord,pair⟩ := rule i hi
  refine ⟨fun x hx => by rw [eq x hx]; exact ok x hx,?_,?_⟩
  · intro fixed
    refine ⟨fun l => ?_,fun l => ?_⟩
    · rw [omitted,same]
      exact (ord fixed).1 l
    · rw [same]
      exact (ord fixed).2 l
  · intro ne l
    rw [same]
    exact pair ne l

end
end MultiTotal.Graph.Extraction
