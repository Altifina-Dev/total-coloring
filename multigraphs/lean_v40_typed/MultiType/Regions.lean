import MultiType.Ready
import MultiSlot.Tight

/-! The two host indices of each remaining core, and the precise
domain fixed by the preceding coloring. -/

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


theorem index_sides (i : X.later.idx) :
    i = X.later.left i.val.1 ∨ i = X.later.pair (X.later.left i.val.1) := by
  rcases i with ⟨⟨s,(_|_)⟩,h⟩
  · exact .inl rfl
  · right
    have ne : (X.later.data s).side false ≠ (X.later.data s).side true :=
      h.resolve_left (by simp)
    simp [Selection.pair,Selection.left,ne]

def remaining := univ.filter (fun s : X.later.cores => ¬(T).test s)

def area (s : X.later.cores) := region (P) (.inr (X.later.left s))

theorem areas_disjoint (s t : X.later.cores) (ne : s ≠ t) :
    Disjoint (X.area c s) (X.area c t) :=
  X.later.core_disjoint (T) X.bound X.positive ne

theorem first_target (S : ↥X.A) : X.targetPart c (.inl S) :=
  (Z).mem_targets.mpr (.inl S.property)

theorem later_target (i : X.later.idx) : X.targetPart c (.inr i) ↔ (T).test i.val.1 :=
  ⟨X.target_test c i,fun h => (Z).mem_targets.mpr (.inr ⟨i,h,rfl⟩)⟩

theorem in_area (i : X.later.idx) : (P).part (.inr i) ⊆ X.area c i.val.1 := by
  intro x hx
  rcases X.index_sides i with h|h
  · exact mem_union_left _ (show x ∈ (P).part (.inr (X.later.left i.val.1)) by rwa [← h])
  · exact mem_union_right _
      (show x ∈ (P).part (.inr (X.later.pair (X.later.left i.val.1))) by rwa [← h])

theorem exterior_out {x : V} (hx : x ∈ (Z).exterior G D) :
    x ∉ (X.remaining c).biUnion (X.area c) := by
  intro hit
  obtain ⟨s,_,mem⟩ := mem_biUnion.mp hit
  have outside := (X.parts_exterior c x).mpr hx
  exact (mem_union.mp mem).elim (outside _) (outside _)

set_option maxHeartbeats 2400000 in
theorem targets_out {i : ↥X.A ⊕ X.later.idx} (hi : X.targetPart c i)
    {x : V} (hx : x ∈ (P).part i) : x ∉ (X.remaining c).biUnion (X.area c) := by
  intro hit
  obtain ⟨s,hs,mem⟩ := mem_biUnion.mp hit
  have skip := (mem_filter.mp hs).2
  rcases mem_union.mp mem with l | r
  · have eq : i = .inr (X.later.left s) := (P).unique (j := .inr (X.later.left s)) hx l
    rw [eq] at hi
    exact skip ((X.later_target c (X.later.left s)).mp hi)
  · have eq : i = .inr (X.later.pair (X.later.left s)) := (P).unique (j := .inr (X.later.pair (X.later.left s))) hx r
    rw [eq] at hi
    have test := (X.later_target c (X.later.pair (X.later.left s))).mp hi
    rw [X.later.pair_core] at test
    exact skip test

theorem covered_before {x : V} (hx : x ∉ (X.remaining c).biUnion (X.area c)) :
    x ∈ (Z).exterior G D ∨ ∃ i, X.targetPart c i ∧ x ∈ (P).part i := by
  by_cases out : (P).exterior x
  · exact .inl ((X.parts_exterior c x).mp out)
  unfold Parts.exterior at out
  push Not at out
  obtain ⟨i,hi⟩ := out
  refine .inr ⟨i,?_,hi⟩
  rcases i with S|i
  · exact X.first_target c S
  apply (X.later_target c i).mpr
  by_contra skip
  exact hx (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,skip⟩,X.in_area c i hi⟩)

end
end MultiTotal.Graph.Extraction
