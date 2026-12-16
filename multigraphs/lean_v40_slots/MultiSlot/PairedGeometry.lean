import MultiOwner.Geometry
import MultiReserve.Load

/-!
# Geometry for the slot counts

Both sides of a later core use the same test. The kept incidence
bound for a later part remains valid when the part is tight.
Regularity converts these two bounds to a bound on the size difference.
-/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
open private later_cost from MultiMain.GeometryExtraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a θ : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem target_opposite (i : ↥X.A ⊕ X.later.idx)
    (target : (P).part i ∈ (Z).targets G D X.A) :
    (P).part ((P).opposite i) ∈ (Z).targets G D X.A := by
  rcases i with s | j
  · exact target
  refine (Z).mem_targets.mpr (.inr ⟨X.later.pair j,?_,rfl⟩)
  change (T).test (X.later.pair j).val.1
  rw [X.later.pair_core]
  exact X.target_test c j target

theorem small_upper (concl : X.Conclusions c θ)
    (i : ↥X.A ⊕ X.later.idx) (sm : X.smallPart c i) :
    (((P).part i).card:ℝ) ≤ (1-c.ρ/2)*D := by
  rcases i with s | j
  · exact False.elim sm
  exact ((concl.2.1 j).2.2.2.1 sm.1 sm.2).2.1

theorem paired_mass (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (i : ↥X.A ⊕ X.later.idx) (_target : (P).part i ∈ (Z).targets G D X.A)
    (pair : (P).opposite i ≠ i) :
    (Group.incidences G (G.keptEdges (P)) ((P).part i) : ℝ) ≤ 3*rate N n*D^2 := by
  rcases i with s | j
  · exact (pair rfl).elim
  rw [Group.incidences,Nat.cast_sum]
  exact later_cost X c concl reg le_rfl j

theorem paired_difference (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (i : ↥X.A ⊕ X.later.idx) (target : (P).part i ∈ (Z).targets G D X.A)
    (pair : (P).opposite i ≠ i) :
    |(((P).part i).card:ℝ) - ((P).part ((P).opposite i)).card| ≤ 3*rate N n*D := by
  have other : (P).opposite ((P).opposite i) ≠ (P).opposite i := by
    rw [(P).inv]
    exact pair.symm
  have left : (G.partLoad (P) i:ℝ) ≤ 3*rate N n*D^2 :=
    X.paired_mass c concl reg i target pair
  have right : (G.partLoad (P) ((P).opposite i):ℝ) ≤ 3*rate N n*D^2 :=
    X.paired_mass c concl reg _ (X.target_opposite c i target) other
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr X.positive
  apply le_of_mul_le_mul_left _ dp
  rw [← abs_of_pos dp,← abs_mul,abs_of_pos dp,← Stage.paired_diff G (P) reg pair]
  apply abs_le.mpr
  constructor
  · linarith only [right,Nat.cast_nonneg (α := ℝ) (G.partLoad (P) i)]
  · linarith only [left,Nat.cast_nonneg (α := ℝ) (G.partLoad (P) ((P).opposite i))]

end MultiTotal.Graph.Extraction
