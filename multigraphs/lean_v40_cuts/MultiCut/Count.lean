import MultiStep.Active
import MultiWalk.First

/-! Internal counts and star sizes after restriction to the active
vertices. -/

namespace MultiTotal.Walk

open Finset Factor Graph
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
    (X : Finset V)

omit [DecidableEq E] in
theorem inside_active (T : Finset (↥X)) :
    G.inside (T.map (put X)) ⊆ G.inside X := by
  intro e he
  obtain ⟨_,a,b⟩ := mem_filter.mp he
  obtain ⟨x,_,ha⟩ := mem_map.mp a
  obtain ⟨y,_,hb⟩ := mem_map.mp b
  exact mem_filter.mpr ⟨mem_univ _,ha ▸ x.property,hb ▸ y.property⟩

omit [DecidableEq E] in
private theorem inside_mem (U : Finset V) (e : E) :
    e ∈ G.inside U ↔ G.a e ∈ U ∧ G.b e ∈ U :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem narrow_count (U : Finset E) (T : Finset (↥X)) :
    count (induced G X) (narrow G X U) T =
      count G (U ∩ G.inside X) (T.map (put X)) := by
  let f := Function.Embedding.subtype (fun e => e ∈ G.inside X)
  have ins : (induced G X).inside T =
      narrow G X (G.inside (T.map (put X))) := by
    ext e
    rw [mem_narrow]
    have a (x : ↥X) : x.val ∈ T.map (put X) ↔ x ∈ T := mem_map' (put X)
    have h := and_congr (a ((induced G X).a e)) (a ((induced G X).b e))
    rw [inside_mem, inside_mem]
    exact h.symm
  have eq : ((induced G X).inside T ∩ narrow G X U).map f =
      G.inside (T.map (put X)) ∩ (U ∩ G.inside X) := by
    rw [ins, ← narrow_inter, map_narrow, inter_assoc]
  rw [count, count, ← eq, card_map]

theorem narrow_close {R' : Finset E} {t w : ℝ} (T : Finset (↥X))
    (ok : |count G (R' ∩ G.inside X) (T.map (put X)) -
      w * count G (G.inside X) (T.map (put X))| ≤ t * (T.map (put X)).card) :
    |count (induced G X) (narrow G X R') T -
      w * count (induced G X) univ T| ≤ t * T.card := by
  have eq : narrow G X univ = univ := by ext; simp
  rw [← eq, narrow_count, narrow_count, univ_inter]
  rwa [card_map] at ok

theorem narrow_degree (x : ↥X) :
    (induced G X).deg x ≤ G.deg x.val := by
  have h := narrow_star_le G X univ x
  have eq : narrow G X univ = univ := by ext; simp
  rw [eq] at h
  exact h

end
end MultiTotal.Walk
