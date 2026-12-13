import TotalColoring.FlowWatchSets
import TotalColoring.FlowTable

/-! All transfer tests have linear size. The start count follows
from the two side tests of an ordinary block and the live part of
a neighborhood. No start belongs to a paired block. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L β γ s : ℝ} {d r : ℕ} {R : P.Rows G L d}
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}

theorem mem_visitSets [DecidableEq (P.Vertex G L d)]
    (Y : Finset (P.Vertex G L d)) (hy : Y ∈ P.visitSets G R) :
    (∃ y, Y = (P.host G R).neighborFinset y) ∨ (∃ i, Y = univ.map (P.embed G L d i)) ∨
      ∃ i, P.opposite i ≠ i ∧ Y = P.originalCore G L d i := by
  rcases mem_union.mp hy with row | core
  · rcases mem_union.mp row with line | pad
    · obtain ⟨y,_,rfl⟩ := mem_image.mp line
      exact .inl ⟨y, rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp pad
    exact .inr (.inl ⟨i, rfl⟩)
  obtain ⟨i,_,rfl⟩ := mem_image.mp core
  exact .inr (.inr ⟨i.val, i.property, rfl⟩)

theorem Realized.visit_size (h : P.Realized G R β) (lp : 1 ≤ L)
    (Y : Finset (P.Vertex G L d)) (hy : Y ∈ P.visitSets G R) :
    (Y.card : ℝ) ≤ 4002 * L * d := by
  have block (i : I) : ((univ.map (P.embed G L d i)).card : ℝ) ≤ 2001 * L * d := by
    rw [card_map, card_univ]
    exact h.order i
  have part (i : I) : ((P.originalPart G L d i).card : ℝ) ≤ 2001 * L * d := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (block i)
    intro x hx
    obtain ⟨y,mem,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨.inl (.inl ⟨y,mem⟩),mem_univ _,rfl⟩
  rcases mem_visitSets Y hy with ⟨y,rfl⟩ | ⟨i,rfl⟩ | ⟨i,_,rfl⟩
  · rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular y]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [lp])
  · linarith only [block i, Nat.cast_nonneg (α := ℝ) (univ.map (P.embed G L d i)).card]
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  linarith only [part i, part (P.opposite i)]

theorem Early.visit_starts (early : P.Early G R B w γ s) (c : Fin r)
    (Y : Finset (P.Vertex G L d)) (hy : Y ∈ P.visitSets G R) :
    ((P.misses G B c ∩ Y).card : ℝ) ≤ 4 * 85^4 * (d : ℝ)^((1:ℝ)/3) := by
  rcases mem_visitSets Y hy with ⟨y,rfl⟩ | ⟨i,rfl⟩ | ⟨i,paired,rfl⟩
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      ((early.spread.size c _ (P.watch_neighbor G R y)).trans ?_)
    · intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      obtain ⟨live,free⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨b,live⟩,free⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · by_cases ordinary : P.opposite i = i
    · rw [← P.both_sides G L d i]
      let X := (P.longSet G L d i).filter (B.free c)
      let Z := (P.shortSet G L d i).filter (B.free c)
      refine le_trans (Nat.cast_le.mpr ((card_le_card ?_).trans (card_union_le X Z))) ?_
      · intro x hx
        obtain ⟨a,b⟩ := mem_inter.mp hx
        have free := (mem_filter.mp a).2
        exact mem_union.mpr ((mem_union.mp b).imp
          (fun m => mem_filter.mpr ⟨m,free⟩) (fun m => mem_filter.mpr ⟨m,free⟩))
      rw [Nat.cast_add]
      exact (add_le_add (early.spread.size c _ (P.watch_long G R i ordinary))
        (early.spread.size c _ (P.watch_short G R i ordinary))).trans_eq (by ring)
    have out : Disjoint (P.misses G B c) (univ.map (P.embed G L d i)) := by
      exact disjoint_left.mpr fun x hx =>
        (P.mem_liveZone G L d x).mp (mem_filter.mp hx).1 i ordinary
    rw [disjoint_iff_inter_eq_empty.mp out, card_empty, Nat.cast_zero]
    positivity
  have out : Disjoint (P.misses G B c) (P.originalCore G L d i) := disjoint_left.mpr fun x hx =>
    P.liveZone_outside G L d x (mem_filter.mp hx).1 _ (P.originalCore_mem G L d i paired)
  rw [disjoint_iff_inter_eq_empty.mp out, card_empty, Nat.cast_zero]
  positivity

end TotalColoring.Host.Parts
