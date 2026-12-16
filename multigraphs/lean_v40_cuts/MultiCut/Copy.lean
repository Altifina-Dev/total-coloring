import MultiStep.Restore
import MultiStep.Induce

/-! Tracking a family of original names in an ambient graph with
extra vertices and edges. -/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V W E F : Type} (G : Graph V E) (H : Graph W F) (v : V ↪ W) (f : E ↪ F)

structure Copy : Prop where
  left : ∀ e, H.a (f e) = v (G.a e)
  right : ∀ e, H.b (f e) = v (G.b e)

variable {G H v f} (e : Copy G H v f)
include e

theorem Copy.inc (x : V) (a : E) : H.Inc (v x) (f a) ↔ G.Inc x a := by
  simp [Graph.Inc, e.left, e.right]

theorem Copy.star (R : Finset E) (x : V) :
    H.star (R.map f) (v x) = (G.star R x).map f := by
  ext a
  rw [H.mem_star, mem_map, mem_map]
  constructor
  · rintro ⟨⟨b,hb,rfl⟩,hx⟩
    exact ⟨b,G.mem_star.mpr ⟨hb,(e.inc x b).mp hx⟩,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨h,i⟩ := G.mem_star.mp hb
    exact ⟨⟨b,h,rfl⟩,(e.inc x b).mpr i⟩

theorem Copy.degree [Fintype E] (x : V) :
    (H.star (univ.map f) (v x)).card = G.deg x := by rw [e.star, card_map]; rfl

variable [Fintype E] [Fintype F] [DecidableEq F]

theorem Copy.inside (T : Finset V) :
    H.inside (T.map v) ∩ univ.map f = (G.inside T).map f := by
  ext a
  rw [mem_inter, mem_map, mem_map]
  constructor
  · rintro ⟨h, b, _, rfl⟩
    refine ⟨b,?_,rfl⟩
    simpa only [Graph.inside, mem_filter, mem_univ, true_and, e.left, e.right, mem_map']
      using h
  · rintro ⟨b,h,rfl⟩
    refine ⟨?_,b,mem_univ _,rfl⟩
    simpa only [Graph.inside, mem_filter, mem_univ, true_and, e.left, e.right, mem_map']
      using h

theorem Copy.count (T : Finset V) :
    Factor.count H (univ.map f) (T.map v) = ((G.inside T).card : ℝ) := by
  rw [Factor.count, e.inside, card_map]

end
end MultiTotal.Walk
