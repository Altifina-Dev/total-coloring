import MultiFactors.Ground

/-!
The initial induced-edge estimates at the padding vertices.
A virtual edge has both ends in the padding. Every other
internal edge meeting the padding can be charged at an endpoint
there. In the doubled edge count the costs are 0.05D and 0.02D
per padding vertex, respectively.
-/

namespace MultiTotal.Division.Frame

open Finset
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p} [Fintype E]

private theorem inside_iff {S : Finset V} {e : E} :
    e ∈ G.inside S ↔ G.a e ∈ S ∧ G.b e ∈ S := by
  simp only [Graph.inside,mem_filter,mem_univ,true_and]

variable [DecidableEq E] [DecidableEq V] (T : Frame P C)

private theorem separate (S : Finset V)
    (ends : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad) :
    G.inside S ∩ T.A ⊆
      ((G.inside (S \ T.pad) ∩ T.A) ∪
        (G.inside (S ∩ T.pad) ∩ (T.A ∩ T.virtual))) ∪
        (S ∩ T.pad).biUnion (G.star (T.A \ T.virtual)) := by
  intro e he
  obtain ⟨hit,mem⟩ := mem_inter.mp he
  obtain ⟨a,b⟩ := inside_iff.mp hit
  by_cases virt : e ∈ T.virtual
  · obtain ⟨left,right⟩ := ends e virt
    exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
      ⟨inside_iff.mpr ⟨mem_inter.mpr ⟨a,left⟩,mem_inter.mpr ⟨b,right⟩⟩,
        mem_inter.mpr ⟨mem,virt⟩⟩))
  have other := mem_sdiff.mpr ⟨mem,virt⟩
  by_cases left : G.a e ∈ T.pad
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨G.a e,mem_inter.mpr ⟨a,left⟩,G.mem_star.mpr ⟨other,.inl rfl⟩⟩)
  by_cases right : G.b e ∈ T.pad
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨G.b e,mem_inter.mpr ⟨b,right⟩,G.mem_star.mpr ⟨other,.inr rfl⟩⟩)
  exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
    ⟨inside_iff.mpr ⟨mem_sdiff.mpr ⟨a,left⟩,mem_sdiff.mpr ⟨b,right⟩⟩,mem⟩))

theorem padding_cost
    (inside : ∀ S ⊆ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ (T.A ∩ T.virtual)).card:ℝ) ≤ 0.05*T.D*S.card)
    (other : ∀ x ∈ T.pad, ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ 0.01*T.D)
    (ends : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad)
    (S : Finset V) (size : S.card ≤ T.n) :
    2*((G.inside S ∩ T.A).card:ℝ) ≤ 2*((G.inside (S \ T.pad) ∩ T.A).card:ℝ) +
      0.07*T.D*(S ∩ T.pad).card := by
  let U := S ∩ T.pad
  have main := inside U inter_subset_right ((card_le_card inter_subset_left).trans size)
  have tail : (∑ x ∈ U, ((G.star (T.A \ T.virtual) x).card:ℝ)) ≤ U.card*(0.01*T.D) := by
    refine (sum_le_sum fun x hx => other x (mem_inter.mp hx).2).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have count := (card_le_card (T.separate S ends)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have le : ((G.inside S ∩ T.A).card:ℝ) ≤ ((G.inside (S \ T.pad) ∩ T.A).card:ℝ) +
      ((G.inside U ∩ (T.A ∩ T.virtual)).card:ℝ) +
      ∑ x ∈ U, ((G.star (T.A \ T.virtual) x).card:ℝ) := by
    exact_mod_cast count
  change _ ≤ _ + (0.07:ℝ)*T.D*U.card
  linarith only [main,tail,le]

theorem regular_gap
    (outer : ∀ S ⊆ P.X \ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ T.A).card:ℝ) ≤ (1-2*T.g)*T.D*S.card)
    (inside : ∀ S ⊆ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ (T.A ∩ T.virtual)).card:ℝ) ≤ 0.05*T.D*S.card)
    (other : ∀ x ∈ T.pad, ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ 0.01*T.D)
    (ends : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad) (small : T.g ≤ 0.24) :
    ∀ S ⊆ P.X, S.card ≤ T.n →
      2*((G.inside S ∩ T.A).card:ℝ) ≤ (1-2*T.g)*T.D*S.card := by
  intro S sub size
  have away : S \ T.pad ⊆ P.X \ T.pad := by
    intro x hx
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have first := outer _ away ((card_le_card sdiff_subset).trans size)
  have parts : (S.card:ℝ) = ((S ∩ T.pad).card:ℝ) + (S \ T.pad).card :=
    by exact_mod_cast (card_inter_add_card_sdiff S T.pad).symm
  have rate : (0.07:ℝ) ≤ 1-2*T.g := by linarith only [small]
  rw [parts]
  linarith only [first,T.padding_cost inside other ends S size,
    mul_le_mul_of_nonneg_right rate (show 0 ≤ (T.D:ℝ)*(S ∩ T.pad).card by positivity)]

theorem padding_sparse
    (inside : ∀ S ⊆ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ (T.A ∩ T.virtual)).card:ℝ) ≤ 0.05*T.D*S.card)
    (other : ∀ x ∈ T.pad, ((G.star (T.A \ T.virtual) x).card:ℝ) ≤ 0.01*T.D)
    (ends : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad) (tiny : T.ε ≤ 0.01) :
    ∀ S ⊆ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ T.A).card:ℝ) ≤ (0.1-2*T.ε)*T.D*S.card := by
  intro S sub size
  have bound := T.padding_cost inside other ends S size
  have empty : G.inside ∅ = ∅ := by ext e; simp [inside_iff]
  rw [sdiff_eq_empty_iff_subset.mpr sub,empty,empty_inter,card_empty,Nat.cast_zero,
    mul_zero,zero_add,inter_eq_left.mpr sub] at bound
  have rate : (0.07:ℝ) ≤ 0.1-2*T.ε := by linarith only [tiny]
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end MultiTotal.Division.Frame
