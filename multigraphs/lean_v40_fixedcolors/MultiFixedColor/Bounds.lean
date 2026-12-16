import MultiSlot.Tight
import MultiFixedTrade.Geometry

/-! Boundary degrees and the mass on a tested part. The lower
bound uses the multiplicity scale for every later part. -/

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

theorem fixed_owner_geometry (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = d)
    (cost : 3*Selection.rate N n ≤ 100*w) (scale : 2*c.θ ≤ a)
    (i : ↥X.A ⊕ X.later.idx) (target : (P).part i ∈ (Z).targets G d X.A) :
    (∀ v ∈ (P).part i, ((G.star (G.keptEdges (P)) v).card : ℝ) ≤ a*d) ∧
    (Group.incidences G (G.keptEdges (P)) ((P).part i) : ℝ) ≤ 100*w*d^2 ∧
    ((|(((P).part i).card : ℝ) - d| ≤ 2*c.ρ*d ∧ ¬ X.smallPart c i) ∨
      (8*t*d ≤ (((P).part i).card : ℝ) ∧ ((P).part i).card ≤ d ∧ X.smallPart c i)) := by
  have mass : (Group.incidences G (G.keptEdges (P)) ((P).part i) : ℝ) ≤ 100*w*d^2 := by
    rw [Group.incidences,Nat.cast_sum]
    rcases i with s | j
    · rw [G.kept_sum_ordinary (P) (i := .inl s) rfl]
      exact (concl.1.1 s.val s.property).2.2.1
    · exact X.later_weight (T) cost j
  have degree (inner : ∀ v ∈ (P).part i,
      (1-a)*d ≤ ((G.star (G.retainedPart (P) i) v).card : ℝ)) :
      ∀ v ∈ (P).part i, ((G.star (G.keptEdges (P)) v).card : ℝ) ≤ a*d := by
    intro v hv
    rw [G.kept_missing (P) reg hv]
    linarith only [inner v hv]
  rcases i with s | j
  · have first := concl.1.1 s.val s.property
    refine ⟨degree ?_,mass,.inl ⟨first.1,fun h => h⟩⟩
    rw [(Z).hostParts_first X.bound X.positive X.first (X.later.host_away (T)) s]
    exact first.2.2.2.1
  have test := X.target_test c j target
  by_cases tight : (Z).tight j
  · obtain ⟨size,inner,_⟩ := (concl.2.1 j).2.2.2.2.2.2.1 test tight
    refine ⟨degree ?_,mass,.inl ⟨size,fun h => h.2 tight⟩⟩
    rw [(Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) j]
    exact inner
  have small : X.smallPart c (.inr j) := ⟨test,tight⟩
  have bounds := X.fixed_small_bounds c concl.2.1 le_rfl reg
  refine ⟨fun v hv => (bounds.cap _ small v hv).trans
    (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)),mass,
    .inr ⟨?_,bounds.order _ small,small⟩⟩
  exact (concl.2.1 j).1

variable (concl : X.FixedConclusions c t ε)

include concl

theorem fixed_size (i : ↥X.A ⊕ X.later.idx) :
    8*t*d ≤ (((P).part i).card:ℝ) := by
  rcases i with s | i
  · exact (concl.1.2 s.val s.property).1
  · exact (concl.2.1 i).1

theorem fixed_ungrouped (i : X.later.idx) (hi : Sum.inr i ∈ (X.grouping (T)).K) :
    0.52*d ≤ Walk.width ((P).part (.inr i)) ((P).part ((P).opposite (.inr i))) := by
  rw [show (0.52:ℝ) = 52/100 by norm_num]
  exact ((concl.2.1 i).2.2.2.1 ((X.group_later (T) i).mp hi)).le

theorem fixed_diff (i : ↥X.A ⊕ X.later.idx) (pair : (P).opposite i ≠ i) :
    |(((P).part i).card:ℝ) - ((P).part ((P).opposite i)).card| ≤ 3*Selection.rate N n*d := by
  rcases i with s | i
  · exact (pair rfl).elim
  · exact (concl.2.1 i).2.2.2.2.2.1

end
end MultiTotal.Graph.Extraction
