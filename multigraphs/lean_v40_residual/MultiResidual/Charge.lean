import MultiInputs.Estimates

/-! Initial charge for missing virtual incidences. At a regular
vertex the private pairs are absent. The entered virtual names
and the added pairs share a single budget. -/

namespace MultiTotal.Residual

open Finset Division Division.Frame Iteration Restriction Projection Inputs
open scoped Classical
noncomputable section

variable {V E I J C K : Type} {G : Graph V E} {p t : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {Y R : K → Finset V} {X U : Finset (Finset V)}
    {A : Finset E} {N : ℕ} {b η δ : ℝ} {M : Fin t → Finset E}
    {D F : Fin t → Finset (V × V)}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem star_sum (G : Graph V E) (M : Fin t → Finset E)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) (x : V) :
    ((G.star (univ.biUnion M) x).card:ℝ) = ∑ c, ((G.star (M c) x).card:ℝ) := by
  have pair : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
      (fun c => G.star (M c) x) :=
    fun _ _ _ _ ne => (dis ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [← Nat.cast_sum, ← card_biUnion pair]
  congr 2
  ext e
  simp only [Graph.mem_star,mem_biUnion,mem_univ,true_and]
  grind

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem star_split (G : Graph V E) (M S : Finset E) (x : V) :
    ((G.star (M \ S) x).card:ℝ) + (G.star (M ∩ S) x).card = (G.star M x).card := by
  have dis : Disjoint (G.star (M \ S) x) (G.star (M ∩ S) x) :=
    disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (G.mem_star.mp a).1).2 (mem_inter.mp (G.mem_star.mp b).1).2
  rw [← Nat.cast_add,← card_union_of_disjoint dis]
  congr 2
  ext e
  simp only [Graph.mem_star,mem_union,mem_inter,mem_sdiff]
  tauto

theorem charge (h : Estimates T L Z Y R X U A N δ η b M D F)
    (x : V) (hx : x ∈ P.X ∪ P.W) :
    (t:ℝ) + (G.star (A ∩ T.virtual) x).card ≤
    (G.star (univ.biUnion M \ T.virtual) x).card +
      ((G.star T.virtual x).card:ℝ) + 2*(T.D:ℝ)^((4:ℝ)/5) := by
  have split : (t:ℝ) =
      misses G M D F {x} + added F x + used G M T.virtual x +
        (G.star (univ.biUnion M \ T.virtual) x).card := by
    have eq : univ.biUnion M \ T.virtual = univ.biUnion (fun c => M c \ T.virtual) := by
      ext e
      simp only [mem_sdiff,mem_biUnion,mem_univ,true_and]
      grind
    rw [eq,star_sum G _ (fun _ _ ne => (h.family.disjoint ne).mono
      sdiff_subset sdiff_subset)]
    unfold misses added used
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _ : Fin t, (1:ℝ) := by simp
      _ = _ := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_singleton,pairStar_regular (T := T) (h.family.pairs c) x hx,card_empty,Nat.cast_zero]
        linarith only [star_split G (M c) T.virtual x]
  linarith only [split,h.one x hx,h.virtual x]

end
end MultiTotal.Residual
