import MultiTotal.Counts
import MultiTotal.PaletteGraph
import Overfull.V64PartitionScales

/-! The induced multigraph keeps exactly the original names whose endpoints lie in U. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (U : Finset V)

def cutTo : Overfull.V64.Multigraph U (G.inside U) where
  ends e := (⟨G.a e, (mem_filter.mp e.property).2.1⟩, ⟨G.b e, (mem_filter.mp e.property).2.2⟩)
  loopless e h := G.ne e (congrArg Subtype.val h)

theorem cutTo_degree (x : U) : (G.cutTo U).degree x = (G.star (G.inside U) x.val).card := by
  let f := Function.Embedding.subtype (fun e => e ∈ G.inside U)
  have he : ((G.cutTo U).incidentEdges x).map f = G.star (G.inside U) x.val := by
    ext e
    rw [mem_map, G.mem_star]
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z.property,?_⟩
      rw [Overfull.V64.Multigraph.mem_incidentEdges] at hz
      simpa only [Overfull.V64.Multigraph.Incident, cutTo, Subtype.ext_iff, eq_comm, Inc, f,
        Function.Embedding.subtype_apply] using hz
    · rintro ⟨he,h⟩
      refine ⟨⟨e,he⟩,?_,rfl⟩
      rw [Overfull.V64.Multigraph.mem_incidentEdges]
      simpa only [Overfull.V64.Multigraph.Incident, cutTo, Subtype.ext_iff, eq_comm, Inc] using h
  rw [← he, card_map]
  rfl

theorem cutTo_multiplicity (x y : U) :
    (G.cutTo U).multiplicity x y = (G.bundle x.val y.val).card := by
  let f := Function.Embedding.subtype (fun e => e ∈ G.inside U)
  have he : ((G.cutTo U).parallelEdges x y).map f = G.toOverfull.parallelEdges x.val y.val := by
    ext e
    rw [mem_map, Overfull.V64.Multigraph.parallelEdges, Overfull.V64.Multigraph.parallelEdges,
      mem_filter, and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [Overfull.V64.Multigraph.Joins, cutTo, toOverfull, Prod.mk.injEq, Subtype.ext_iff,
        f, Function.Embedding.subtype_apply] using (mem_filter.mp hz).2
    · intro h
      simp only [Overfull.V64.Multigraph.Joins, toOverfull, Prod.mk.injEq] at h
      have inside : e ∈ G.inside U := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb]
      refine ⟨⟨e,inside⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simpa only [Overfull.V64.Multigraph.Joins, cutTo, Prod.mk.injEq, Subtype.ext_iff] using h
  rw [← G.toOverfull_parallel, ← he, card_map]
  rfl

variable [Fintype V]

theorem cutTo_bound (x : U) : (G.cutTo U).degree x ≤ G.delta := by
  rw [G.cutTo_degree]
  apply le_trans _ (G.deg_le x.val)
  exact card_le_card fun e he => G.mem_star.mpr ⟨mem_univ _,(G.mem_star.mp he).2⟩

theorem cutTo_loss {D : ℕ} (h : G.delta ≤ D) :
    (∑ x : U, ((D - (G.cutTo U).degree x : ℕ) : ℝ)) =
      (U.card : ℝ)*D - 2*(G.inside U).card := by
  have sum : ∑ x : U, (G.cutTo U).degree x = 2*(G.inside U).card := by
    simp_rw [G.cutTo_degree]
    rw [← G.inside_twice]
    exact sum_attach U (fun v => (G.star (G.inside U) v).card)
  simp_rw [fun x => Nat.cast_sub ((G.cutTo_bound U x).trans h) (R := ℝ)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe,
    ← Nat.cast_sum, sum, Nat.cast_mul, Nat.cast_ofNat]

end
end MultiTotal.Graph
