import MultiSlot.Colors
import MultiSlot.Hits
import MultiSlot.UnusedPlace

/-! Choose unused colors locally, then put the local assignments
on the disjoint target parts. -/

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

def omitted (A : (G.spanning (G.keptEdges (P))).Painting (C)) (v u : V → (C))
    (i : ↥X.A ⊕ X.later.idx) (l : C) : ℕ :=
  A.coverage ((P).part i) l + (((P).part i).filter fun x => v x = l).card +
    (((P).part i).filter fun x => u x = l).card

def filled (A : (G.spanning (G.keptEdges (P))).Painting (C)) (v u : V → (C))
    (U : (↥X.A ⊕ X.later.idx) → (C) → ℕ) (i : ↥X.A ⊕ X.later.idx) : Prop :=
  (∀ x ∈ (P).part i, ¬A.hit (u x) x ∧ v x ≠ u x) ∧
  ((P).opposite i = i →
    (∀ l, Even (((P).part i).card - X.omitted c A v u i l)) ∧
    ∀ l, (((P).part i).filter fun x => u x = l).card ≤ 3) ∧
  ((P).opposite i ≠ i → ∀ l, (((P).part i).filter fun x => u x = l).card = U i l)

include concl reg sc late chosen

set_option maxHeartbeats 3200000 in
theorem fill_part (card : Fintype.card (C) = D+2)
    (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i) :
    ∃ u, X.filled c A v u U i := by
  let _ : Nonempty (Fin r ⊕ Fin p) := Fintype.card_pos_iff.mp (by omega)
  have degree := (X.owner_geometry c concl reg sc.density sc.spread i hi).1
  have free := X.chosen_free c chosen i hi
  by_cases fixed : (P).opposite i = i
  · have room := X.target_room c concl reg sc i hi
    rw [← card] at room
    have low := (X.slot_size c concl reg sc i hi).1
    obtain ⟨_,cap,fit⟩ := (chosen.used i hi).1 fixed
    obtain ⟨u,ok,parity,size⟩ := Slots.ordinary_unused A ((P).part i) v sc free degree room low
      (X.slot_hits c concl reg sc late i hi) cap fit (Slots.ordinary_total G (P) A reg card i fixed v free)
    exact ⟨u,ok,fun _ => ⟨parity,size⟩,fun ne => (ne fixed).elim⟩
  · obtain ⟨u,ok,count⟩ := Slots.paired_unused A ((P).part i) v sc degree
      (chosen.plan i hi fixed).left (X.slot_few c concl reg sc late i hi (.inl fixed))
      ((chosen.used i hi).2 fixed)
    exact ⟨u,ok,fun eq => (fixed eq).elim,fun _ => count⟩

set_option maxHeartbeats 2600000 in
theorem fill_targets (pal : r+p = D+2) :
    ∃ u, ∀ i, X.targetPart c i → X.filled c A v u U i := by
  have card : Fintype.card (C) = D+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  let _ : Nonempty (Fin r ⊕ Fin p) := Fintype.card_pos_iff.mp (by omega)
  choose! w rule using X.fill_part c concl reg sc late chosen card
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
