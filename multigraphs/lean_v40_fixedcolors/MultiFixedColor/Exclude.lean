import MultiDivision.Exclude
import MultiContacts.Pick
import MultiGrouped.Extract
import MultiSlot.Setting
import MultiTotalNext.FirstProposition

/-! Exterior colors exclude vertices according to the number of distinct
neighbors. A hidden small part uses the fixed multiplicity threshold on
either shore. A tight part uses the exterior bound of the extraction. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring.Extraction
open scoped Classical

variable {V E Z B C : Type} [DecidableEq C] [DecidableEq B]
    {G : Graph V E} {H : SimpleGraph Z} [DecidableRel H.Adj]
    {d : ℕ} {θ ν u : ℝ} {O : Finset Z} {L : Finset (Finset Z)}
    {paint : Z → Option C} {e : Z ↪ V} {A : G.Painting B} {f : ↥O → C ⊕ B}

theorem Extended.reached_le (h : Extended H d θ ν O L paint e A f) (hd : 0 < d)
    {S : Finset Z} (hs : S ∈ L) (i : C ⊕ B) (nonneg : 0 ≤ u)
    (per : ∀ x ∈ O, degreeTo H S x ≤ u*d) :
    reached H f S i ≤ (u+2*ν)*d := by
  have eq : 1-(1-u) = u := by ring
  have bound := h.excluded hd hs i (μ := 1-u) (sub_le_self 1 nonneg) (by rw [eq]; exact per)
  rw [eq] at bound
  exact bound

end MultiTotal.Bits

namespace MultiTotal.Graph.Extraction

open Finset Selection Bits TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N J : ℕ} {α : ℕ → ℝ} {β γ w a : ℝ} (X : G.Extraction d n N J α w a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

structure FixedExclusions [DecidableEq C] (t ν : ℝ) (f : ↥((Z).exterior G d) → C) : Prop where
  tight : ∀ i, X.targetPart c i → ¬ X.smallPart c i →
    ∀ u, reached G.underlying f ((P).part i) u ≤ (1-c.lam+2*ν)*d
  hidden : ∀ i, X.smallPart c i → ¬ Contacts.Visible G (P) t d i →
    ∀ u, reached G.underlying f ((P).part i) u ≤ (2*t+2*ν)*d

@[instance_reducible] private def colorIndex : Fintype X.later.idx := inferInstance

variable {B W F : Type} [DecidableEq C] [DecidableEq B]
    {M : Graph W F} {A : M.Painting B} {e : V ↪ W} {paint : V → Option C}
    {t q θ ν : ℝ} (concl : X.FixedConclusions c t q) (tp : 0 ≤ t)

include concl tp

set_option maxHeartbeats 1300000 in
theorem fixed_exclusions (f : ↥((Z).exterior G d) → C ⊕ B)
    (h : Extended G.underlying d θ ν ((Z).exterior G d) ((Z).targets G d X.A) paint e A f) :
    X.FixedExclusions c t ν f := by
  have out (x : V) (hx : x ∈ (Z).exterior G d) : (P).exterior x :=
    (X.group_exterior (T) x).mpr hx
  constructor
  · intro i target tight u
    refine h.excluded X.positive target u (μ := c.lam) (by linarith only [c.high]) ?_
    rcases i with s | j
    · exact fun x hx => (concl.1.1 s.val s.property).2.2.2.2.1 x (out x hx (.inl s))
    have test := X.target_test c j target
    have high : (Z).tight j := by_contra fun no => tight ⟨test,no⟩
    obtain ⟨_,_,_,_,_,_,near,_⟩ := concl.2.1 j
    exact (near test high).2.2
  · rintro (s | j) sm hidden u
    · exact sm.elim
    have target : (P).part (.inr j) ∈ (Z).targets G d X.A :=
      (Z).mem_targets.mpr (.inr ⟨j,sm.1,rfl⟩)
    refine h.reached_le X.positive target u (u := 2*t) (by positivity) ?_
    exact fun x hx => le_of_not_gt fun high => hidden ⟨x,out x hx,.inl high.le⟩

set_option maxHeartbeats 650000 in
theorem fixed_exclusions_for (f : ↥((Z).exterior G d) → C ⊕ B) (ft : Fintype X.later.idx)
    (h : Extended G.underlying d θ ν ((Z).exterior G d)
      (@Absorption.targets V E X.later.idx ft _ (Z) G _ d X.A) paint e A f) :
    X.FixedExclusions c t ν f := by
  have eq : ft = colorIndex X := Subsingleton.elim _ _
  subst ft
  exact X.fixed_exclusions c concl tp f h

end
end MultiTotal.Graph.Extraction
