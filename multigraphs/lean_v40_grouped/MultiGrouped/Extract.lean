import MultiGrouped.Core
import MultiTotalNext.FirstProposition
import MultiTotalNext.PadSelected

/-! The grouping uses the pre-absorption order of the larger shore.
All parts of an ungrouped core remain in the family receiving padding. -/

namespace MultiTotal.Graph.Extraction

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N m α r a β γ)
    (L : X.later.Tests)

abbrev GroupCore := {s : X.later.cores // X.later.Grouped s}

private def keepPart : ↥X.A ⊕ X.later.idx → Prop :=
  Sum.elim (fun _ => True) (fun i => ¬ X.later.Grouped i.val.1)

private theorem index_sides (i : X.later.idx) :
    i = X.later.left i.val.1 ∨ i = X.later.pair (X.later.left i.val.1) := by
  obtain ⟨⟨s,b⟩,hb⟩ := i
  cases b
  · exact Or.inl rfl
  · right
    have ne : (X.later.data s).side false ≠ (X.later.data s).side true :=
      hb.resolve_left (by simp)
    simp [Selection.pair,Selection.left,ne]

def grouping : Grouping (X.later.hostParts L X.bound X.positive X.first) X.GroupCore where
  K := univ.filter X.keepPart
  opp := by
    rintro (s | i) hi
    · exact hi
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change ¬ X.later.Grouped (X.later.pair i).val.1
      rw [X.later.pair_core]
      exact (mem_filter.mp hi).2
  head j := .inr (X.later.left j.val)
  free j h := (mem_filter.mp h).2 j.property
  cover := by
    rintro (s | i) hi
    · exact (hi (mem_filter.mpr ⟨mem_univ _,trivial⟩)).elim
    · have h : X.later.Grouped i.val.1 := by
        by_contra ng
        exact hi (mem_filter.mpr ⟨mem_univ _,ng⟩)
      refine ⟨⟨i.val.1,h⟩,?_⟩
      exact (X.index_sides i).imp (congrArg Sum.inr) (congrArg Sum.inr)
  separate := by
    intro i j h
    apply Subtype.ext
    rcases h with h | h
    · exact congrArg (fun z : X.later.idx => z.val.1) (Sum.inr.inj h)
    · have eq : X.later.left i.val = X.later.pair (X.later.left j.val) := Sum.inr.inj h
      exact (congrArg (fun z : X.later.idx => z.val.1) eq).trans (X.later.pair_core _)

theorem group_first (s : X.A) : Sum.inl s ∈ (X.grouping L).K :=
  mem_filter.mpr ⟨mem_univ _,trivial⟩

theorem group_later (i : X.later.idx) :
    Sum.inr i ∈ (X.grouping L).K ↔ ¬ X.later.Grouped i.val.1 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem enlarged_single (s : X.later.cores) (x : V) :
    x ∈ X.later.enlarged_union L {s.val} ↔
      ∃ i : X.later.idx, i.val.1 = s ∧ x ∈ (X.later.absorb L).enlarged G D i := by
  simp only [Selection.enlarged_union,mem_biUnion,mem_filter,mem_univ,true_and,
    mem_singleton,Subtype.val_inj]

theorem group_body [DecidableEq V] (j : X.GroupCore) :
    (X.grouping L).body j = X.later.enlarged_union L {j.val.val} := by
  ext x
  rw [Grouping.mem_body,X.enlarged_single]
  change x ∈ (X.later.absorb L).enlarged G D (X.later.left j.val) ∨
    x ∈ (X.later.absorb L).enlarged G D (X.later.pair (X.later.left j.val)) ↔ _
  constructor
  · rintro (hx | hx)
    · exact ⟨X.later.left j.val,rfl,hx⟩
    · exact ⟨X.later.pair (X.later.left j.val),X.later.pair_core _,hx⟩
  · rintro ⟨i,eq,hx⟩
    have sides := X.index_sides i
    rw [eq] at sides
    rcases sides with h | h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (h ▸ hx)

theorem group_exterior (x : V) :
    (X.later.hostParts L X.bound X.positive X.first).exterior x ↔
      x ∈ (X.later.absorb L).exterior G D :=
  (X.later.absorb L).hostParts_exterior X.bound X.positive X.first (X.later.host_away L)
    (X.later.host_exterior L) x

end
end MultiTotal.Graph.Extraction
