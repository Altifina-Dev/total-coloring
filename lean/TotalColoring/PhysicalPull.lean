import TotalColoring.KempeTotals

/-! Return from the physical host to the original vertices after
deleting auxiliary edges. An edge incident to an embedded vertex has
both ends in the image, so each free color and each degree is preserved. -/

namespace TotalColoring.Oriented.System

open Finset SimpleGraph
open scoped Classical

variable {V Z C : Type}

namespace Classes

variable {K : SimpleGraph V} (M : Classes K C) (j : Z ↪ V) (L : SimpleGraph Z)
    (same : ∀ x y, K.Adj (j x) (j y) ↔ L.Adj x y)

def pull : Classes L C where
  edge c x y := M.edge c (j x) (j y)
  sub h := (same _ _).mp (M.sub h)
  symm h := M.symm h
  unique h k := j.injective (M.unique h k)
  color h k := M.color h k

theorem pull_cover (full : M.covers) : (M.pull j L same).covers :=
  fun x y h => full (j x) (j y) ((same x y).mpr h)

variable (inside : ∀ x y, K.Adj (j x) y → ∃ z, j z = y)
include inside

theorem pull_free (c : C) (x : Z) :
    (M.pull j L same).free c x ↔ M.free c (j x) := by
  constructor
  · intro free y edge
    obtain ⟨z, rfl⟩ := inside x y (M.sub edge)
    exact free z edge
  · exact fun free y edge => free (j y) edge

theorem pull_count (c : C) (S : Finset Z) :
    (M.pull j L same).count c S = M.count c (S.map j) := by
  simp only [count, filter_map, Function.comp_def, card_map, M.pull_free j L same inside]

theorem pull_discrepancy (S T : Finset Z) (c : C) :
    (M.pull j L same).discrepancy S T c = M.discrepancy (S.map j) (T.map j) c := by
  simp only [discrepancy, M.pull_count j L same inside, card_map]

end Classes

variable [Fintype V] [Fintype Z] (K : SimpleGraph V) [DecidableRel K.Adj]
    (j : Z ↪ V) (L : SimpleGraph Z) [DecidableRel L.Adj]
    (same : ∀ x y, K.Adj (j x) (j y) ↔ L.Adj x y)
    (inside : ∀ x y, K.Adj (j x) y → ∃ z, j z = y)

include same inside

theorem pull_degree (x : Z) : K.degree (j x) = L.degree x := by
  have eq : K.neighborFinset (j x) = (L.neighborFinset x).map j := by
    ext y
    rw [mem_neighborFinset, mem_map]
    constructor
    · intro adj
      obtain ⟨z, rfl⟩ := inside x y adj
      exact ⟨z, (mem_neighborFinset _ _ _).mpr ((same x z).mp adj), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (same x z).mpr ((mem_neighborFinset _ _ _).mp hz)
  rw [← card_neighborFinset_eq_degree, eq, card_map, card_neighborFinset_eq_degree]

theorem pull_volume (S : Finset Z) : volume K (S.map j) = volume L S := by
  simp only [volume, sum_map, pull_degree K j L same inside]

end TotalColoring.Oriented.System
