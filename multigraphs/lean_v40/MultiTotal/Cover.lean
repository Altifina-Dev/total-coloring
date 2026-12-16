import MultiTotal.CoverCount

/-!
# The covering lemma for loopless multigraphs

Section 4, lemma `lem:cover` of v40. All the intermediate choices are made
among subsets of the original finite sets of edges and target vertices.
-/

namespace MultiTotal.Graph

open Finset Covering
open scoped Classical

variable {V E : Type} (G : Graph V E)

/-- Repartition the same edges into a matching covering Z and avoiding W,
and a remainder with distinct tails in T. -/
theorem cover {M₀ R₀ : Finset E} {T W Z : Finset V}
    (disj : Disjoint M₀ R₀) (hw : Disjoint W (T ∪ Z))
    (hm : G.Matching M₀) (ha : G.Avoids M₀ W) (ho : G.Oriented R₀ T)
    (hd : ∀ v ∈ Z, 1 + 2 * (if v ∈ T then 1 else 0) ≤ (G.star R₀ v).card) :
    ∃ M R : Finset E, Disjoint M R ∧ M ∪ R = M₀ ∪ R₀ ∧ G.Matching M ∧ G.Avoids M W ∧
      G.Oriented R T ∧ ∀ v ∈ Z, 1 ≤ (G.star M v).card := by
  obtain ⟨f₀, inj, tail⟩ := ho
  let H := M₀ ∪ R₀
  have A₀ : Admissible G H T W M₀ R₀ f₀ := ⟨disj, rfl, hm, ha, inj, tail⟩
  let candidates := H.powerset.filter fun M => ∃ R f, Admissible G H T W M R f
  have mem {N L g} (B : Admissible G H T W N L g) : N ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, L, g, B⟩
    rw [← B.union]
    exact subset_union_left
  obtain ⟨M, hM, maxM⟩ := exists_max_image candidates (fun N => (hits G N Z).card)
    ⟨M₀, mem A₀⟩
  obtain ⟨R, f, A⟩ := (mem_filter.mp hM).2
  have top : Optimal G H T W Z M := fun _ _ _ B => maxM _ (mem B)
  refine ⟨M, R, A.disj, A.union, A.matching, A.avoids, ⟨f, A.inj, A.tail⟩, ?_⟩
  intro z hz
  by_cases hit : Hit G M z
  · obtain ⟨e, he, hi⟩ := hit
    exact card_pos.mpr ⟨e, G.mem_star.mpr ⟨he, hi⟩⟩
  · obtain ⟨X, sub, hzX, link⟩ := marked A top hw hz hit
    exact (obstruction A₀ A hzX hit (fun v hv => hd v (sub hv)) link).elim

end MultiTotal.Graph
