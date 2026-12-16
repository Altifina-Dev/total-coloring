import MultiStep.Zones
import MultiMain.InitialCosts

/-! Test every host neighborhood and each union of opposite pads,
restricted to active vertices. Opposite orientations give one test. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

def visitClip {V : Type} (X Y : Finset V) : Finset (↥X) :=
  univ.filter fun v : X => v.val ∈ Y

@[simp] theorem mem_visitClip {V : Type} {X Y : Finset V} {v : X} :
    v ∈ visitClip X Y ↔ v.val ∈ Y := by
  simp only [visitClip, mem_filter, mem_univ, true_and]

theorem visitClip_card {V : Type} (X Y : Finset V) : (visitClip X Y).card ≤ Y.card := by
  rw [← card_map (put X)]
  refine card_le_card ?_
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  exact mem_visitClip.mp hw

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d

def visitUnion (N d : ℕ) (i : I) :=
  padSet (G.padEmbed P N d) i ∪ padSet (G.padEmbed P N d) (P.opposite i)

def visitFamily : Finset (Finset (↥(active G P N d))) :=
  univ.image (fun y => visitClip (X) (((H).view univ).neighborFinset y)) ∪
  univ.image (fun i => visitClip (X) (visitUnion G P N d i))

theorem visit_neighbors (y) :
    visitClip (X) (((H).view univ).neighborFinset y) ∈ visitFamily G P Q :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ y))

theorem visit_union (i : I) :
    visitClip (X) (visitUnion G P N d i) ∈ visitFamily G P Q :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))

theorem visit_incidence (host : ∀ x, (H).deg x = d) :
    ∀ v, ((visitFamily G P Q).filter fun Y => v ∈ Y).card ≤ d+2 := by
  intro v
  let f := fun y => visitClip (X) (((H).view univ).neighborFinset y)
  have neigh : ((univ.image f).filter fun Y => v ∈ Y).card ≤ d := by
    have sub : (univ.image f).filter (fun Y => v ∈ Y) ⊆
        (((H).view univ).neighborFinset v.val).image f := by
      intro Y hY
      obtain ⟨hit,hv⟩ := mem_filter.mp hY
      obtain ⟨y,_,rfl⟩ := mem_image.mp hit
      exact mem_image_of_mem _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_visitClip.mp hv)).symm)
    exact (card_le_card sub).trans (card_image_le.trans ((Nat.le_add_right _ _).trans
      (((H).neighbor_load v.val).trans_eq (host v.val))))
  have block (i : I) (hi : v.val ∈ visitUnion G P N d i) :
      ∃ j, atBlock G P N d v.val = some j ∧ visitUnion G P N d i = visitUnion G P N d j := by
    rcases mem_union.mp hi with a | b
    · exact ⟨i,(block_pad G P _ _).mp a,rfl⟩
    refine ⟨P.opposite i,(block_pad G P _ _).mp b,?_⟩
    rw [visitUnion,visitUnion,P.inv,union_comm]
  rw [visitFamily, filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add neigh
    ((card_le_one.mpr ?_).trans (by decide : 1 ≤ 2)))
  intro Y hY Z hZ
  obtain ⟨y,hy⟩ := mem_filter.mp hY
  obtain ⟨z,hz⟩ := mem_filter.mp hZ
  obtain ⟨i,_,rfl⟩ := mem_image.mp y
  obtain ⟨j,_,rfl⟩ := mem_image.mp z
  obtain ⟨a,ha,ea⟩ := block i (mem_visitClip.mp hy)
  obtain ⟨b,hb,eb⟩ := block j (mem_visitClip.mp hz)
  rw [ea,eb,Option.some.inj (ha.symm.trans hb)]

theorem visit_size (host : ∀ x, (H).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i)) (np : 0 < N) :
    ∀ Y ∈ visitFamily G P Q, (Y.card : ℝ) ≤ 4002*(N:ℝ)*d := by
  intro Y hY
  suffices Y.card ≤ 4002*N*d by exact_mod_cast this
  rcases mem_union.mp hY with a | b
  · obtain ⟨y,_,rfl⟩ := mem_image.mp a
    refine (visitClip_card _ _).trans ((Nat.le_add_right _ _).trans
      (((H).neighbor_load y).trans ?_))
    rw [host]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨i,_,rfl⟩ := mem_image.mp b
  have bound (j : I) : (padSet (G.padEmbed P N d) j).card ≤ 2001*N*d := by
    rw [padSet, card_map, card_univ]
    exact (pads j).order
  exact (visitClip_card _ _).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (bound i) (bound (P.opposite i))).trans_eq (by ring)))

end
end MultiTotal.Stage
