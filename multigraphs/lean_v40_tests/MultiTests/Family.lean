import MultiTests.Watch
import MultiRegions.Base

/-! Test the active neighborhoods, the original parts and all
mixed cores. Each vertex occurs in at most one part and one core.
Only the active names contribute to the neighborhood count. -/

namespace MultiTotal.Tests

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem one {I V : Type} [Fintype I] [DecidableEq V] (f : I → Finset V)
    (dis : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (x : V) :
    ((univ.image f).filter fun Y => x ∈ Y).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro U hu T ht
  obtain ⟨hit,hx⟩ := mem_filter.mp hu
  obtain ⟨hit',hy⟩ := mem_filter.mp ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp hit
  obtain ⟨j,_,rfl⟩ := mem_image.mp hit'
  exact congrArg f (by_contra fun ne => disjoint_left.mp (dis i j ne) hx hy)

private theorem neighborhood_load {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    ((univ.image fun y => H.neighborFinset y).filter fun Y => x ∈ Y).card ≤
      (H.neighborFinset x).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := fun y => H.neighborFinset y))
  intro Y hY
  obtain ⟨hit,hx⟩ := mem_filter.mp hY
  obtain ⟨y,_,rfl⟩ := mem_image.mp hit
  exact mem_image_of_mem _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr
    ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).symm)

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    [DecidableEq V] {N d : ℕ}

section

variable (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "H" => reserved C G Q univ

def family : Finset (Finset ↥T) :=
  univ.image (fun x => ((M).view H).neighborFinset x) ∪
  univ.image (fun i => (P.part i).map (orig C G N d)) ∪
  univ.image (Regions.cores C G N d)

omit [DecidableEq V] in
theorem mem_family (Y : Finset ↥T) : Y ∈ family C G Q ↔
    (∃ x, ((M).view H).neighborFinset x = Y) ∨
    (∃ i, (P.part i).map (orig C G N d) = Y) ∨
    (∃ i, Regions.cores C G N d i = Y) := by
  simp only [family,mem_union,mem_image,mem_univ,true_and,or_assoc]

variable (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
include reg

omit [Fintype I] [Fintype J] [DecidableEq V] in
theorem neighborhood_size (x : ↥T) : (((M).view H).neighborFinset x).card ≤ d := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact (Factor.view_degree M H x).trans (Rows.degree C G Q reg univ x)

theorem incidence (x : ↥T) :
    ((family C G Q).filter fun Y => x ∈ Y).card ≤ d+2 := by
  rw [family,filter_union,filter_union]
  change _ ≤ (d+1)+1
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · exact (neighborhood_load ((M).view H) x).trans (neighborhood_size C G Q reg x)
  · exact one _ (fun i j ne => (disjoint_map _).mpr (P.disjoint i j ne)) x
  · exact one _ (zones C G N d).dis x

omit [DecidableEq V] in
theorem size (bounds : G.PadBounds P N d) (np : 1 ≤ N)
    (upper : ∀ i, ((Regions.cores C G N d i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (Y : Finset ↥T) (hY : Y ∈ family C G Q) : (Y.card:ℝ) ≤ 4002*N*d := by
  have large : (1:ℝ) ≤ N := by exact_mod_cast np
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (N:ℝ)+2 ≤ 4002*N by linarith only [large]) (Nat.cast_nonneg d))
  rcases (mem_family C G Q Y).mp hY with ⟨x,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (Nat.cast_le.mpr (neighborhood_size C G Q reg x)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [large]))
  · rw [card_map]
    exact_mod_cast bounds.size i
  · exact upper i

end

variable {C : Grouping P J} {G : Graph V E} {μ : ℕ} {θ : ℝ} (B : Packing C G μ d θ)
    (Q : G.PadGraphs C.pads N d) (reg : ∀ x, (G.padHost C.pads Q).deg x = d)

local notation "S" => live C G N d
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "D" => Support.graph (C.support G Q reg) B
local notation "W" => GroupBalance.watch D (Finset.image f S) (sides B N)

theorem cover [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (Y : Finset ↥(vertices C G N d)) (hY : Y ∈ family C G Q) :
    ∃ X ∈ insert ∅ W, ∃ X' ∈ insert ∅ W, (Y ∩ S).image f ⊆ X ∪ X' := by
  rcases (mem_family C G Q Y).mp hY with ⟨x,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact watch_neighborhood B Q reg x
  · exact watch_part B Q reg i
  · refine ⟨∅,mem_insert_self _ _,∅,mem_insert_self _ _,?_⟩
    intro z hz
    obtain ⟨x,hit,rfl⟩ := mem_image.mp hz
    obtain ⟨core,vis⟩ := mem_inter.mp hit
    exact ((zones C G N d).out x vis i core).elim

end
end MultiTotal.Tests
