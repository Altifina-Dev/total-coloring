import MultiBalance.StripPainting
import MultiMain.GeometryExtraction

/-!
# Forbidden colors at the next core

Every kept edge at a vertex blocks its own color and the current label
of its other endpoint. This includes all edges within either partite
set of a bipartite core, even if both endpoints are still to be colored.
-/

namespace MultiTotal.Typed

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I C : Type} (G : Graph V E) [Fintype C] [DecidableEq C]

def blocked {R : Finset E} (A : (G.spanning R).Painting C) (f : V → C) (x : V) :=
  (univ.filter fun c => A.hit c x) ∪ (G.star R x).image (fun e => f (G.other x e))

theorem blocked_card {R : Finset E} (A : (G.spanning R).Painting C) (f : V → C) (x : V) :
    (blocked G A f x).card ≤ 2*(G.star R x).card := by
  unfold blocked
  refine (card_union_le _ _).trans ?_
  rw [A.hit_card,G.spanning_deg,two_mul]
  exact Nat.add_le_add_left card_image_le _

theorem blocked_hit {R : Finset E} (A : (G.spanning R).Painting C) (f : V → C)
    {x : V} {c : C} (hit : A.hit c x) : c ∈ blocked G A f x :=
  mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hit⟩)

variable [Fintype E] (H : Parts I V) {i : I} {x y : V}

private theorem kept_neighbor (hx : x ∈ H.part i) (hy : y ∉ H.part (H.opposite i))
    (adj : G.underlying.Adj x y) :
    ∃ e ∈ G.star (G.keptEdges H) x, G.other x e = y := by
  obtain ⟨ne,e,left,right⟩ := adj
  refine ⟨e,G.mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,left⟩,?_⟩
  · intro j hj
    have both : (x ∈ H.part j ∧ y ∈ H.part (H.opposite j)) ∨
        (y ∈ H.part j ∧ x ∈ H.part (H.opposite j)) := by
      have := (mem_filter.mp hj).2
      grind [Graph.Inc]
    apply hy
    rcases both with ⟨a,b⟩ | ⟨a,b⟩
    · rw [H.unique hx a]
      exact b
    · rw [H.unique hx b,H.inv]
      exact a
  · grind [Graph.Inc,Graph.other]

theorem blocked_adj (A : (G.spanning (G.keptEdges H)).Painting C) (f : V → C)
    (hx : x ∈ H.part i) (hy : y ∉ H.part (H.opposite i)) (adj : G.underlying.Adj x y) :
    f y ∈ blocked G A f x := by
  obtain ⟨e,he,rfl⟩ := kept_neighbor G H hx hy adj
  exact mem_union_right _ (mem_image.mpr ⟨e,he,rfl⟩)

theorem same_side [DecidableRel G.underlying.Adj] (pair : H.opposite i ≠ i)
    (hx : x ∈ H.part i) :
    ((H.part i).filter (G.underlying.Adj x)).card ≤ (G.star (G.keptEdges H) x).card := by
  refine (card_le_card (t := (G.star (G.keptEdges H) x).image (G.other x)) ?_).trans card_image_le
  intro y hy
  obtain ⟨mem,adj⟩ := mem_filter.mp hy
  exact mem_image.mpr (kept_neighbor G H hx (fun h => pair (H.unique h mem)) adj)

end
end MultiTotal.Typed

namespace MultiTotal.Graph.Extraction

open Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a θ : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem typed_degree (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (i : X.later.idx) (skip : ¬ (T).test i.val.1) (x : V) (hx : x ∈ (P).part (.inr i)) :
    ((G.star (G.keptEdges (P)) x).card:ℝ) ≤ α (X.later.data i.val.1).j*D := by
  rw [G.kept_missing (P) reg hx,
    (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) i]
  linarith only [(concl.2.1 i).2.2.2.2 skip x hx]

end MultiTotal.Graph.Extraction
