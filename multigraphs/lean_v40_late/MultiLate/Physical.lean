import MultiStep.Exact
import MultiBalance.StripGeometry

/-!
Physical incidences at original vertices use exactly the nonvirtual
names on the boundary. Removing the paired auxiliary vertices leaves
all these incidences in the stripped graph. Recoloring repartitions
the same names, so their total is preserved on every part.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

private theorem fixed_sum {V E D : Type} [DecidableEq E] [Fintype D]
    (H : Graph V E) (M : D → Finset E) (dis : Pairwise fun i j => Disjoint (M i) (M j))
    (W : Finset E) (v : V) :
    (∑ j, (H.star (M j ∩ W) v).card) = (H.star (univ.biUnion M ∩ W) v).card := by
  let L := fun j => H.star (M j ∩ W) v
  have sub (j) : L j ⊆ M j := (filter_subset _ _).trans inter_subset_left
  have pair : (↑(univ : Finset D) : Set D).PairwiseDisjoint L :=
    fun j _ k _ ne => (dis ne).mono (sub j) (sub k)
  change (∑ j, (L j).card) = _
  rw [← card_biUnion pair]
  apply congrArg Finset.card
  ext e
  simp only [L, Graph.mem_star, mem_inter, mem_biUnion, mem_univ, true_and]
  grind

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U : Fin r → Finset (↥C ⊕ J.edgeSet))
    (A : (stripped G P Q C J U).Painting (Fin r))

local notation "H" => G.padHost P Q
local notation "B" => onHost G P Q C J

theorem boundary_star_total (dis : Pairwise fun i j => Disjoint (U i) (U j)) (v : V) :
    (∑ j, ((B).star (usedBase G P Q C J (paintClass A) j) (.inl v)).card) =
      ∑ j, ((B).star (usedBase G P Q C J U j) (.inl v)).card := by
  unfold usedBase
  rw [fixed_sum _ _ (paintClass_disjoint A), fixed_sum _ _ dis, paintClass_union]
  apply congrArg Finset.card
  ext e
  simp only [Graph.mem_star, mem_inter, mem_strip, mem_biUnion, mem_univ, true_and]
  constructor
  · exact fun ⟨⟨⟨u,_⟩,b⟩,i⟩ => ⟨⟨u,b⟩,i⟩
  rintro ⟨⟨u,b⟩,i⟩
  refine ⟨⟨⟨u,?_⟩,b⟩,i⟩
  have same := base_keep G P Q C J b
  rcases i with h | h
  · have a : keepVertex G P ((B).a e) := .inr (by rw [h]; rfl)
    exact ⟨a,same.mp a⟩
  · have a : keepVertex G P ((B).b e) := .inr (by rw [h]; rfl)
    exact ⟨same.mpr a,a⟩

theorem boundary_total (dis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) :
    (∑ j, boundaryCount G P Q C J (paintClass A) i j) =
      ∑ j, boundaryCount G P Q C J U i j := by
  unfold boundaryCount
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => boundary_star_total G P Q C J U A dis x.val

variable {G P Q C J U A} {R F : Finset (G.padHost P Q).EdgeType}
    {T : Fin r → Finset (G.padHost P Q).EdgeType}
    (back : Returned G P Q C J U A R F T) (names : ExactNames G P Q C J U A T)

include back names

theorem Returned.physical_star (x : G.PadVertex P N d) (j : Fin r) :
    ((H).star (T j ∩ univ.filter (fun e => e.isLeft)) x).card =
      ((B).star (usedBase G P Q C J (paintClass A) j) x).card := by
  let Z := T j ∩ univ.filter (fun e => e.isLeft)
  have old {e : (H).EdgeType} (he : e ∈ (H).star Z x) : e ∈ C :=
    back.sub j (mem_inter.mp ((H).mem_star.mp he).1).1
  refine card_bij (fun e he => (Sum.inl ⟨e,old he⟩ : ↥C ⊕ J.edgeSet)) ?_ ?_ ?_
  · intro e he
    obtain ⟨mem,inc⟩ := (H).mem_star.mp he
    obtain ⟨hc,base⟩ := mem_inter.mp mem
    exact (B).mem_star.mpr ⟨mem_inter.mpr ⟨(names.mem ⟨e,old he⟩ j).mp hc,
      (base_mem G P Q C J).mpr ⟨⟨e,old he⟩,rfl,(mem_filter.mp base).2⟩⟩,inc⟩
  · intro e he f hf eq
    exact congrArg Subtype.val (Sum.inl.inj eq)
  · intro e he
    obtain ⟨mem,inc⟩ := (B).mem_star.mp he
    obtain ⟨t,rfl,hl⟩ := used_old G P Q C J (paintClass A) j e mem
    exact ⟨t.val,(H).mem_star.mpr ⟨mem_inter.mpr ⟨(names.mem t j).mpr (mem_inter.mp mem).1,
      mem_filter.mpr ⟨mem_univ _,hl⟩⟩,inc⟩,rfl⟩

theorem Returned.physical_hits (i : I) (j : Fin r) :
    hits (H) ((P.part i).map Function.Embedding.inl) (T j ∩ univ.filter (fun e => e.isLeft)) =
      boundaryCount G P Q C J (paintClass A) i j := by
  rw [hits, sum_map, boundaryCount]
  simp only [back.physical_star names]
  exact (sum_attach (P.part i) (fun x =>
    ((B).star (usedBase G P Q C J (paintClass A) j) (.inl x)).card)).symm

theorem Returned.physical_total (dis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) :
    (∑ j, hits (H) ((P.part i).map Function.Embedding.inl)
      (T j ∩ univ.filter (fun e => e.isLeft))) = ∑ j, boundaryCount G P Q C J U i j := by
  simp only [back.physical_hits names]
  exact boundary_total G P Q C J U A dis i

end
end MultiTotal.Stage
