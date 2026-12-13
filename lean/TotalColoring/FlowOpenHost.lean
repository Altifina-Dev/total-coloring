import TotalColoring.FlowOpenTests
import TotalColoring.FlowWatchSizes

/-! Index paired cores in both orientations. A self-paired index gives an
empty terminal test with nominal width d. A vertex belongs to at most
one part and at most two oriented core tests. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System Selection
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (d : ℕ)

def openCore (i : I) := if P.opposite i ≠ i then P.originalCore G L d i else ∅

def openWidth (i : I) := if P.opposite i ≠ i then P.width i else (d:ℝ)

abbrev openPaths (r n : ℕ) :
    OpenIndex (P.Vertex G L d) (Fin r) I → Finset (Trial (P.Vertex G L d) (Fin r) n) :=
  Oriented.System.openPaths (P.originalPart G L d) (P.openCore G L d) n

abbrev openCount (r : ℕ) (δ : ℝ) : OpenIndex (P.Vertex G L d) (Fin r) I → ℕ :=
  Oriented.System.openCount d δ (P.openWidth d)

omit [Fintype V] in
theorem open_part_few (x : P.Vertex G L d) :
    (univ.filter fun i => x ∈ P.originalPart G L d i).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi k hk
  exact P.originalPart_unique G L d (mem_filter.mp hi).2 (mem_filter.mp hk).2

omit [Fintype V] in
theorem open_core_few (x : P.Vertex G L d) :
    (univ.filter fun i => x ∈ P.openCore G L d i).card ≤ 2 := by
  let W := univ.filter fun i => x ∈ P.originalPart G L d i
  have sub : (univ.filter fun i => x ∈ P.openCore G L d i) ⊆ W ∪ W.image P.opposite := by
    intro i hi
    have hit := (mem_filter.mp hi).2
    rw [openCore] at hit
    split at hit
    · rcases mem_union.mp hit with left | right
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, left⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨P.opposite i, mem_filter.mpr ⟨mem_univ _,right⟩, P.inv i⟩)
    · exact (notMem_empty _ hit).elim
  have small : W.card ≤ 1 := P.open_part_few G L d x
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add small (card_image_le.trans small))

variable {P G L d} {β : ℝ} {R : P.Rows G L d} (real : P.Realized G R β)

include real

theorem open_part_size (lp : 1 ≤ L) (i : I) :
    ((P.originalPart G L d i).card : ℝ) ≤ 4002*L*d := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (real.visit_size lp _ (P.visit_block G R i))
  intro x hx
  obtain ⟨y, mem, rfl⟩ := mem_map.mp hx
  exact mem_map.mpr ⟨.inl (.inl ⟨y, mem⟩),mem_univ _,rfl⟩

theorem open_core_size (lp : 1 ≤ L) (i : I) :
    ((P.openCore G L d i).card : ℝ) ≤ 4002*L*d := by
  rw [openCore]
  split
  next hi => exact real.visit_size lp _ (P.visit_core G R i hi)
  have := zero_lt_one.trans_le lp
  rw [card_empty, Nat.cast_zero]
  positivity

end
end TotalColoring.Host.Parts
