import TotalColoring.StagesSupply
import TotalColoring.OddReduction

/-! The two sides of each replacement graph as vertex sets in the
host. All sides are tested. Only a paired core permits exchanges. -/

namespace TotalColoring.Host.Parts

open Finset SimpleGraph Restore
open scoped Classical
noncomputable section

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d : ℕ}

abbrev Paired := {i : I // P.opposite i ≠ i}

def longSet (L : ℝ) (d : ℕ) (i : I) :=
  (univ.map (.inl : P.Long G L d i ↪ P.Block G L d i)).map (P.embed G L d i)

def shortSet (L : ℝ) (d : ℕ) (i : I) :=
  (univ.map (.inr : P.Short G L d i ↪ P.Block G L d i)).map (P.embed G L d i)

theorem mem_longSet (i : I) (x : P.Vertex G L d) :
    x ∈ P.longSet G L d i ↔ ∃ y, P.embed G L d i (.inl y) = x := by
  simp [longSet]

theorem mem_shortSet (i : I) (x : P.Vertex G L d) :
    x ∈ P.shortSet G L d i ↔ ∃ z, P.embed G L d i (.inr z) = x := by
  simp [shortSet]

theorem both_sides (L : ℝ) (d : ℕ) (i : I) :
    P.longSet G L d i ∪ P.shortSet G L d i = univ.map (P.embed G L d i) := by
  ext x
  rw [mem_union, P.mem_longSet, P.mem_shortSet, mem_map]
  constructor
  · rintro (⟨y, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨.inl y, mem_univ _, rfl⟩
    · exact ⟨.inr z, mem_univ _, rfl⟩
  · rintro ⟨y | z, _, rfl⟩
    · exact .inl ⟨y, rfl⟩
    · exact .inr ⟨z, rfl⟩

theorem apart (L : ℝ) (d : ℕ) : Sides (P.longSet G L d) (P.shortSet G L d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, rfl⟩ := (P.mem_longSet G i x).mp hx
    obtain ⟨z, eq⟩ := (P.mem_longSet G j _).mp hy
    exact ne (P.separate G L d _ _ _ _ eq.symm)
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, rfl⟩ := (P.mem_shortSet G i x).mp hx
    obtain ⟨z, eq⟩ := (P.mem_shortSet G j _).mp hy
    exact ne (P.separate G L d _ _ _ _ eq.symm)
  · intro i j
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, rfl⟩ := (P.mem_longSet G i x).mp hx
    obtain ⟨z, eq⟩ := (P.mem_shortSet G j _).mp hy
    have same := P.separate G L d _ _ _ _ eq
    subst j
    exact Sum.inr_ne_inl ((P.embed G L d i).injective eq)

abbrev pairedLong (L : ℝ) (d : ℕ) (i : P.Paired) := P.longSet G L d i.val
abbrev pairedShort (L : ℝ) (d : ℕ) (i : P.Paired) := P.shortSet G L d i.val

theorem paired_apart (L : ℝ) (d : ℕ) : Sides (P.pairedLong G L d) (P.pairedShort G L d) := by
  have sep := P.apart G L d
  exact ⟨fun _ _ h => sep.left (Subtype.val_injective.ne h),
    fun _ _ h => sep.right (Subtype.val_injective.ne h), fun i j => sep.sep i.val j.val⟩

end
end TotalColoring.Host.Parts
