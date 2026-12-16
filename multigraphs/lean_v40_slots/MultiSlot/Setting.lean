import MultiSlot.Scale
import MultiInc.Fresh
import MultiOwner.Result

/-! Local hypotheses for the slot construction, on the host of
Theorem 5.6. A color is removed only at an exposed small core. -/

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

def targetPart (i : ↥X.A ⊕ X.later.idx) := (P).part i ∈ (Z).targets G D X.A

def excludeSlots (A : (G.spanning (G.keptEdges (P))).Painting (C)) (f : ↥((Z).exterior G D) → C)
    (i : ↥X.A ⊕ X.later.idx) : Finset (C) :=
  if X.smallPart c i ∧ Visible G (P) D i then
    univ.filter fun l => (D:ℝ)/100 <
      ((((P).part i).filter fun x => l ∈ forbidden G A f x).card:ℝ)
  else ∅

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)

theorem excluded_visible (i : ↥X.A ⊕ X.later.idx) (h : (X.excludeSlots c A f i).Nonempty) :
    X.smallPart c i ∧ Visible G (P) D i := by
  by_contra no
  simp [excludeSlots,no] at h

theorem excluded_good (i : ↥X.A ⊕ X.later.idx) (sm : X.smallPart c i) (vis : Visible G (P) D i)
    (l : C) (good : l ∉ X.excludeSlots c A f i) :
    ((((P).part i).filter fun x => l ∈ forbidden G A f x).card:ℝ) ≤ D/100 := by
  by_contra! many
  apply good
  rw [excludeSlots,ite_eq_left ⟨sm,vis⟩]
  exact mem_filter.mpr ⟨mem_univ _,many⟩

include concl reg sc in
theorem excluded_size (i : ↥X.A ⊕ X.later.idx) :
    ((X.excludeSlots c A f i).card:ℝ) ≤ 200*(η)*D := by
  unfold excludeSlots
  split
  · rename_i h
    apply Owners.forbidden_many G A f (X.all_exterior c sc.density) X.positive
    rw [Group.incidences,Nat.cast_sum]
    exact (X.small_bounds c concl reg).mass i h.1
  · rw [card_empty,Nat.cast_zero]
    unfold Selection.rate
    positivity

include concl reg sc in
theorem slot_size (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i) :
    0.49*D ≤ (((P).part i).card:ℝ) ∧ (((P).part i).card:ℝ) ≤ 1.01*D := by
  rcases (X.owner_geometry c concl reg sc.density sc.spread i ht).2.2 with
    ⟨size,_⟩ | ⟨low,high,_⟩
  · exact sc.orders size
  refine ⟨low,?_⟩
  linarith only [(Nat.cast_le (α := ℝ)).mpr high,Nat.cast_nonneg (α := ℝ) D]

include late sc in
theorem slot_incidence (i : ↥X.A ⊕ X.later.idx) (l : C) :
    (A.coverage ((P).part i) l:ℝ)*D ≤
      (Group.incidences G (G.keptEdges (P)) ((P).part i):ℝ) + z*D^2 := by
  have h := mul_le_mul_of_nonneg_right (late.general i l) (Nat.cast_nonneg (α := ℝ) D)
  rw [Real.sqrt_sq sc.limits.root,add_mul,mul_assoc,mul_assoc,← pow_two,← density_eq G (P) X.positive] at h
  exact h

end
end MultiTotal.Graph.Extraction
