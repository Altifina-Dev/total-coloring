import MultiSurvive.Small
import MultiGroup.Names

/-!
# Geometry of the parts used for owner assignments

Use the original edge names left after deleting the retained edges.
For a distinguished part their incidences count boundary edges. For a
later part the same sum counts missing retained incidences, including
both ends of a remaining edge within a part.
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

/-- Every later part contains an original vertex, which determines its
index uniquely even after absorption. -/
theorem target_test (i : X.later.idx)
    (target : (P).part (.inr i) ∈ (Z).targets G D X.A) : (Z).tested i := by
  obtain ⟨x,hx⟩ := card_pos.mp ((X.later.data i.val.1).positive i.val.2)
  have mem : x ∈ (P).part (.inr i) := (Z).old_sub G D i hx
  rcases ((Z).mem_targets.mp target) with first | ⟨j,test,eq⟩
  · have clash : (Sum.inr i : ↥X.A ⊕ X.later.idx) = .inl ⟨_,first⟩ :=
      (P).unique mem mem
    exact (Sum.inr_ne_inl clash).elim
  · have hj : x ∈ (Z).enlarged G D j := by rw [eq]; exact mem
    have same : i = j := Sum.inr.inj ((P).unique (j := .inr j) mem hj)
    exact same.symm ▸ test

theorem owner_geometry (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*Selection.rate N n ≤ 100*z) (scale : 2*c.θ ≤ a)
    (i : ↥X.A ⊕ X.later.idx) (target : (P).part i ∈ (Z).targets G D X.A) :
    (∀ v ∈ (P).part i, ((G.star (G.keptEdges (P)) v).card : ℝ) ≤ a*D) ∧
    (Group.incidences G (G.keptEdges (P)) ((P).part i) : ℝ) ≤ 100*z*D^2 ∧
    ((|(((P).part i).card : ℝ) - D| ≤ 2*c.ρ*D ∧ ¬ X.smallPart c i) ∨
      (0.49*D ≤ (((P).part i).card : ℝ) ∧ ((P).part i).card ≤ D ∧ X.smallPart c i)) := by
  have mass : (Group.incidences G (G.keptEdges (P)) ((P).part i) : ℝ) ≤ 100*z*D^2 := by
    rw [Group.incidences,Nat.cast_sum]
    rcases i with s | j
    · rw [G.kept_sum_ordinary (P) (i := .inl s) rfl]
      exact (concl.1 s.val s.property).2.2.1
    · exact later_cost X c concl reg cost j
  have degree (inner : ∀ v ∈ (P).part i,
      (1-a)*D ≤ ((G.star (G.retainedPart (P) i) v).card : ℝ)) :
      ∀ v ∈ (P).part i, ((G.star (G.keptEdges (P)) v).card : ℝ) ≤ a*D := by
    intro v hv
    rw [G.kept_missing (P) reg hv]
    linarith only [inner v hv]
  rcases i with s | j
  · have first := concl.1 s.val s.property
    refine ⟨degree ?_,mass,.inl ⟨first.1,fun h => h⟩⟩
    rw [(Z).hostParts_first X.bound X.positive X.first (X.later.host_away (T)) s]
    exact first.2.2.2.1
  have test := X.target_test c j target
  by_cases tight : (Z).tight j
  · obtain ⟨size,inner,_⟩ := (concl.2.1 j).2.2.1 test tight
    refine ⟨degree ?_,mass,.inl ⟨size,fun h => h.2 tight⟩⟩
    rw [(Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) j]
    exact inner
  have small : X.smallPart c (.inr j) := ⟨test,tight⟩
  have bounds := X.small_bounds c concl reg
  refine ⟨fun v hv => (bounds.cap _ small v hv).trans
    (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)),mass,
    .inr ⟨?_,bounds.order _ small,small⟩⟩
  rw [show (0.49:ℝ) = 49/100 by norm_num]
  exact ((concl.2.1 j).2.2.2.1 test tight).1

end MultiTotal.Graph.Extraction
