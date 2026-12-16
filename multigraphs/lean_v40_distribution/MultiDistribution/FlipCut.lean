import MultiDistribution.Regular
import MultiTotalNext.FirstLinks
import MultiTotalNext.RoundSpanning

/-!
# Comparing two cuts in the same set of edge names

For a vertex that changes sides, subtract its incidences to the old
and new sets from its degree. Summing these terms with opposite signs
on the two differences gives the change of the cut. The cross terms
cancel by symmetry, including edges between two changed vertices.
-/

namespace MultiTotal.Distribution

open Finset
open scoped Classical
open private MultiTotal.Distribution.boundary_sum from MultiDistribution.Regular
noncomputable section

variable {V E : Type} (G : Graph V E) (F : Finset E)

def links (x : V) (S : Finset V) : ℝ := (G.spanning F).edgeTo S x

theorem links_star (x : V) (S : Finset V) :
    links G F x S = (((G.star F x).filter fun e => G.other x e ∈ S).card:ℝ) := by
  rw [links,Graph.edgeTo_star]
  apply congrArg Nat.cast
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨inc,mem⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨G.mem_star.mpr ⟨e.property,((G.spanning F).mem_star.mp inc).2⟩,mem⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨hit,mem⟩ := mem_filter.mp he
    obtain ⟨hf,inc⟩ := G.mem_star.mp hit
    exact ⟨⟨e,hf⟩,mem_filter.mpr ⟨(G.spanning F).mem_star.mpr ⟨mem_univ _,inc⟩,mem⟩,rfl⟩

theorem links_nonneg (x : V) (S : Finset V) : 0 ≤ links G F x S := by
  rw [links_star]
  exact Nat.cast_nonneg _

theorem links_mono (x : V) {S T : Finset V} (sub : S ⊆ T) :
    links G F x S ≤ links G F x T :=
  (G.spanning F).edgeTo_mono sub x

theorem links_degree (x : V) (S : Finset V) : links G F x S ≤ (G.star F x).card := by
  rw [links_star]
  exact Nat.cast_le.mpr (card_filter_le _ _)

variable [Fintype E] [DecidableEq E]

def cut (S : Finset V) : ℝ := ((G.boundary S ∩ F).card:ℝ)

def inner (S : Finset V) : ℝ := ((G.inside S ∩ F).card:ℝ)

theorem links_bundles (x : V) (S : Finset V) :
    links G F x S = ∑ y ∈ S, ((G.bundle x y ∩ F).card:ℝ) := by
  unfold links Graph.edgeTo
  refine sum_congr rfl fun y _ => congrArg Nat.cast ?_
  apply card_bij (fun e _ => e.val)
  · exact fun e he =>
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,e.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨hit,hf⟩ := mem_inter.mp he
    exact ⟨⟨e,hf⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hit).2⟩,rfl⟩

theorem links_mult (x : V) (S : Finset V) {μ : ℕ}
    (cap : ∀ y ∈ S, (G.bundle x y ∩ F).card ≤ μ) :
    links G F x S ≤ (μ:ℝ)*S.card := by
  rw [links_bundles]
  refine (sum_le_sum (g := fun _ => (μ:ℝ)) fun y hy => Nat.cast_le.mpr (cap y hy)).trans_eq ?_
  simp [mul_comm]

theorem links_inner (S : Finset V) : (∑ x ∈ S, links G F x S) = 2*inner G F S := by
  unfold links inner
  rw [← G.spanning_inside F S]
  refine (sum_congr rfl fun _ hx => (G.spanning F).edgeTo_inside hx).trans ?_
  exact_mod_cast (G.spanning F).inside_twice S

theorem cut_eq (S : Finset V) :
    cut G F S = (∑ x ∈ S, ((G.star F x).card:ℝ)) - ∑ x ∈ S, links G F x S := by
  rw [links_inner,eq_sub_iff_add_eq,add_comm]
  unfold cut inner
  exact_mod_cast (MultiTotal.Distribution.boundary_sum G F S).symm

variable [DecidableEq V]

theorem cut_change (S T : Finset V) :
    cut G F T - cut G F S =
      (∑ x ∈ T \ S, (((G.star F x).card:ℝ) - links G F x S - links G F x T)) -
      ∑ x ∈ S \ T, (((G.star F x).card:ℝ) - links G F x S - links G F x T) := by
  have cross : (∑ x ∈ T, links G F x S) = ∑ x ∈ S, links G F x T :=
    (G.spanning F).sum_edgeTo_comm T S
  rw [sum_sdiff_sub_sum_sdiff,cut_eq,cut_eq]
  simp only [sum_sub_distrib]
  linarith only [cross]

theorem cut_union {S Y : Finset V} (dis : Disjoint S Y) :
    cut G F (S ∪ Y) = cut G F S + (∑ x ∈ Y, ((G.star F x).card:ℝ)) -
      2*inner G F Y - 2*∑ x ∈ Y, links G F x S := by
  have add (x : V) : links G F x (S ∪ Y) = links G F x S + links G F x Y := by
    unfold links Graph.edgeTo
    exact sum_union dis
  have eq := cut_change G F S (S ∪ Y)
  have out : (S ∪ Y) \ S = Y := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,fun a => disjoint_left.mp dis a h⟩⟩
  rw [out,sdiff_eq_empty_iff_subset.mpr subset_union_left,sum_empty,sub_zero] at eq
  simp only [add,sum_sub_distrib,sum_add_distrib,links_inner G F Y] at eq
  linarith only [eq]

end
end MultiTotal.Distribution
