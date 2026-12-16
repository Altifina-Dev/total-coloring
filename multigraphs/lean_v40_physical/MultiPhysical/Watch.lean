import MultiAccounting.Conclusion
import MultiGroupBalance.Watch

/-! The neighborhood tests in Proposition 14.3 count all regular
vertices. Restricting to live vertices can only decrease the number
of misses. This applies to the compressed neighborhoods and to the
projected neighborhoods of individual original vertices. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Prepare
open scoped Classical
noncomputable section

theorem misses_sum {V E : Type} [DecidableEq V] {t : ℕ}
    (G : Graph V E) (M : Fin t → Finset E) (D F : Fin t → Finset (V × V))
    (T : Finset V) :
    (∑ x ∈ T, misses G M D F {x}) = misses G M D F T := by
  simp only [misses,sum_singleton]
  rw [sum_comm]

private theorem neighbor_mem {V E : Type} [Fintype V] [Fintype E]
    {G : Graph V E} {U : Finset V} {x y : V} (hx : x ∈ GroupBalance.neighbors G U y) :
    x ∈ U ∧ (G.view univ).Adj y x :=
  ⟨(mem_filter.mp hx).2,(SimpleGraph.mem_neighborFinset _ _ _).mp (mem_filter.mp hx).1⟩

variable {V E I J W E₀ : Type} {P : Parts I V} {G : Graph V E}
    [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype J] [DecidableEq E₀]
    {μ d p t N : ℕ} {θ δ η b : ℝ} {C : Grouping P J} {B : Packing C G μ d θ}
    {H : Graph (V ⊕ W) E₀} {A : Finset E₀} {S : Support C G H A d}
    (R : Setup B S p) {U : Finset (B.Point W)}

theorem host (sub : U ⊆ R.regularSet) (x : B.Point W) (hx : x ∈ U) :
    (S.graph B).deg x ≤ d :=
  (R.regular_deg x (sub hx)).le

theorem neighbors_sub (sub : U ⊆ R.regularSet) (y : B.Point W) :
    GroupBalance.neighbors (S.graph B) U y ⊆ nbr (S.graph B) R.regularSet y := by
  intro x hx
  obtain ⟨mem,adj⟩ := neighbor_mem hx
  exact (mem_nbr _ _ _ _).mpr ⟨sub mem,adj⟩

variable {K K' : Type} {L Z : K → Finset (B.Point W)} {Y Y' : K' → Finset (B.Point W)}
    {X : Finset (Finset (B.Point W))} {O : Finset ↥A}
    {M : Fin t → Finset ↥A} {D F : Fin t → Finset (B.Point W × B.Point W)}
    (h : Estimates R.frame L Z Y Y' X R.neighborhoods O N δ η b M D F)
    {a : B.Point W → ℝ}

include h

theorem watch_near (eq : ∀ x ∈ U, a x = misses (S.graph B) M D F {x})
    {T : Finset (B.Point W)} (sub : U ⊆ T) (mem : T ∈ R.neighborhoods) :
    (∑ x ∈ U, a x) ≤ (100+100/δ)*d/N := by
  rw [sum_congr rfl eq]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => misses_nonneg h.family {x})).trans ?_
  rw [misses_sum]
  exact h.near T mem

theorem near (sub : U ⊆ R.regularSet)
    (eq : ∀ x ∈ U, a x = misses (S.graph B) M D F {x}) (y : B.Point W) :
    (∑ x ∈ GroupBalance.neighbors (S.graph B) U y, a x) ≤ (100+100/δ)*d/N :=
  watch_near R h (fun x hx => eq x (neighbor_mem hx).1)
    (neighbors_sub R sub y) (R.aux_mem y)

theorem original_near (sub : U ⊆ R.regularSet)
    (eq : ∀ x ∈ U, a x = misses (S.graph B) M D F {x}) (y : V) :
    (∑ x ∈ orig B U y, a x) ≤ (100+100/δ)*d/N :=
  watch_near R h (fun x hx => eq x (mem_inter.mp hx).1)
    (inter_subset_inter sub (Subset.refl _)) (R.old_mem y)

theorem fresh_off (away : ∀ i, Disjoint U (L i ∪ Z i))
    (c : Fin t) (x y : B.Point W) (xy : (x,y) ∈ F c) : x ∉ U ∧ y ∉ U := by
  obtain ⟨i,side⟩ := (h.family.fresh c x y xy).2
  have out (z) (hz : z ∈ L i ∪ Z i) : z ∉ U := fun hu => disjoint_left.mp (away i) hu hz
  rcases side with ⟨l,r⟩ | ⟨l,r⟩
  · exact ⟨out _ (mem_union_left _ l),out _ (mem_union_right _ r)⟩
  exact ⟨out _ (mem_union_right _ r),out _ (mem_union_left _ l)⟩

end
end MultiTotal.Physical
