import TotalColoring.BalanceData
import TotalColoring.StagesSides

/-! The two original parts of a paired core receive opposite signs.
Use any numbering of the part indices. The definition also works when
one or both of the parts are empty. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℝ) (d : ℕ)

def originalPart (i : I) := (P.part i).map (.inl : V ↪ P.Vertex G L d)

theorem originalPart_unique {i j : I} {x : P.Vertex G L d}
    (hi : x ∈ P.originalPart G L d i) (hj : x ∈ P.originalPart G L d j) : i = j := by
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hi
  obtain ⟨z, hz, eq⟩ := mem_map.mp hj
  have same : z = y := (.inl : V ↪ P.Vertex G L d).injective eq
  exact P.unique hy (same ▸ hz)

theorem originalPart_disjoint (i j : I) (ne : i ≠ j) :
    Disjoint (P.originalPart G L d i) (P.originalPart G L d j) :=
  Finset.disjoint_left.mpr fun _ hi hj => ne (P.originalPart_unique G L d hi hj)

theorem paired_disjoint (i : I) (paired : P.opposite i ≠ i) :
    Disjoint (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) :=
  P.originalPart_disjoint G L d _ _ paired.symm

variable [Fintype I]

def pairedFlip (x : P.Vertex G L d) :=
  ∃ i, x ∈ P.originalPart G L d i ∧ (Fintype.equivFin I) i < (Fintype.equivFin I) (P.opposite i)

theorem pairedFlip_iff {i : I} {x : P.Vertex G L d} (hx : x ∈ P.originalPart G L d i) :
    P.pairedFlip G L d x ↔ (Fintype.equivFin I) i < (Fintype.equivFin I) (P.opposite i) := by
  refine ⟨?_, fun lt => ⟨i, hx, lt⟩⟩
  rintro ⟨j, hj, lt⟩
  rwa [P.originalPart_unique G L d hx hj]

theorem paired_signs (i : I) (paired : P.opposite i ≠ i) :
    ((∀ x ∈ P.originalPart G L d i, ¬ P.pairedFlip G L d x) ∧
      (∀ x ∈ P.originalPart G L d (P.opposite i), P.pairedFlip G L d x)) ∨
    ((∀ x ∈ P.originalPart G L d i, P.pairedFlip G L d x) ∧
      (∀ x ∈ P.originalPart G L d (P.opposite i), ¬ P.pairedFlip G L d x)) := by
  have side {x : P.Vertex G L d} (hx : x ∈ P.originalPart G L d (P.opposite i)) :
      P.pairedFlip G L d x ↔ (Fintype.equivFin I) (P.opposite i) < (Fintype.equivFin I) i := by
    rw [P.pairedFlip_iff G L d hx, P.inv i]
  rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne paired) with lt | gt
  · exact Or.inl ⟨fun _ hx h => lt.not_gt ((P.pairedFlip_iff G L d hx).mp h),
      fun _ hx => (side hx).mpr lt⟩
  · exact Or.inr ⟨fun _ hx => (P.pairedFlip_iff G L d hx).mpr gt,
      fun _ hx h => gt.not_gt ((side hx).mp h)⟩

variable [DecidableEq (P.Vertex G L d)]

def originalCore (i : I) :=
  P.originalPart G L d i ∪ P.originalPart G L d (P.opposite i)

def fineParts := univ.image fun i : P.Paired => P.originalPart G L d i.val

def pairedCores := univ.image fun i : P.Paired => P.originalCore G L d i.val

theorem originalPart_mem (i : I) (paired : P.opposite i ≠ i) :
    P.originalPart G L d i ∈ P.fineParts G L d :=
  mem_image.mpr ⟨⟨i, paired⟩, mem_univ _, rfl⟩

theorem originalCore_mem (i : I) (paired : P.opposite i ≠ i) :
    P.originalCore G L d i ∈ P.pairedCores G L d :=
  mem_image.mpr ⟨⟨i, paired⟩, mem_univ _, rfl⟩

omit [Fintype I] in
private theorem core_member {i : I} {x : P.Vertex G L d} (hx : x ∈ P.originalCore G L d i) :
    ∃ k, x ∈ P.originalPart G L d k ∧ P.originalCore G L d i = P.originalCore G L d k := by
  rcases mem_union.mp hx with left | right
  · exact ⟨i, left, rfl⟩
  · exact ⟨P.opposite i, right, by unfold originalCore; rw [P.inv i, union_comm]⟩

theorem grouping : Kempe.Grouping (P.fineParts G L d) (P.pairedCores G L d)
    (P.pairedFlip G L d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hs T ht ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    exact P.originalPart_disjoint G L d i.val j.val
      (fun e => ne (congrArg (P.originalPart G L d) e))
  · intro S hs T ht ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, hk, ek⟩ := P.core_member G L d hx
    obtain ⟨l, hl, el⟩ := P.core_member G L d hy
    have eq := P.originalPart_unique G L d hk hl
    exact ne (ek.trans ((congrArg (P.originalCore G L d) eq).trans el.symm))
  · intro S hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact ⟨_, P.originalCore_mem G L d i.val i.property, subset_union_left⟩
  · intro S hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    intro x hx y hy
    exact (P.pairedFlip_iff G L d hx).trans (P.pairedFlip_iff G L d hy).symm

end
end TotalColoring.Host.Parts
