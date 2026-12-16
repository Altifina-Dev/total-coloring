import MultiGrouped.Site
import MultiGrouped.Support
import MultiTotalNext.RoundSets
import TotalColoring.EvenHostPowers

/-! The neighborhood tests use the original vertices. A regular point has
at most one original preimage. This controls both the number of tests at
a point and the number of names from each original vertex into the misses. -/

namespace MultiTotal.Prepare

open Finset Graph TotalColoring.Host TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}
    (B : Packing C G μ d θ) (R : Finset (B.Point U))
    (regular : ∀ x, x ∈ R ↔ B.ix x = none)

include regular in
private theorem orig_unique {x y : V} (hx : B.project (.inl x) ∈ R)
    (eq : B.project (U := U) (.inl y) = B.project (.inl x)) : y = x := by
  have off : ¬ C.inside (Sum.inl x : V ⊕ U) := by
    rintro ⟨j,u,hu,e⟩
    have none := (regular _).mp hx
    rw [e,B.group hu] at none
    contradiction
  exact Sum.inl.inj (B.isolated off _ eq)

variable [Fintype V] [DecidableEq (B.Point U)]

def orig (y : V) : Finset (B.Point U) :=
  R ∩ ((G.view univ).neighborFinset y).image (fun x => B.project (.inl x))

theorem orig_sub (y : V) : orig B R y ⊆ R := inter_subset_left

theorem orig_card (reg : ∀ x, G.deg x = d) (y : V) : (orig B R y).card ≤ d := by
  refine ((card_le_card inter_subset_right).trans card_image_le).trans ?_
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact (Factor.view_degree G univ y).trans (reg y).le

include regular in
theorem orig_readers (reg : ∀ x, G.deg x = d) (z : B.Point U) :
    ((univ.image (orig B R)).filter fun t => z ∈ t).card ≤ d := by
  let L := (univ.image (orig B R)).filter fun t => z ∈ t
  rcases L.eq_empty_or_nonempty with h | h
  · change L.card ≤ d
    simp [h]
  obtain ⟨t,ht⟩ := h
  obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  obtain ⟨hz,hit⟩ := mem_inter.mp (mem_filter.mp ht).2
  obtain ⟨x,_,eq⟩ := mem_image.mp hit
  subst z
  have sub : L ⊆ ((G.view univ).neighborFinset x).image (orig B R) := by
    intro t ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    obtain ⟨u,hu,eq⟩ := mem_image.mp (mem_inter.mp (mem_filter.mp ht).2).2
    have same := orig_unique B R regular hz eq
    subst u
    exact mem_image.mpr ⟨y,(SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).symm,rfl⟩
  refine ((card_le_card sub).trans card_image_le).trans ?_
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact (Factor.view_degree G univ x).trans (reg x).le

private def targets (X : Finset (B.Point U)) (y : V) :=
  ((G.view univ).neighborFinset y).filter fun x => B.project (.inl x) ∈ X

include regular in
private theorem targets_card {X : Finset (B.Point U)} (sub : X ⊆ R) (y : V) :
    (targets B X y).card ≤ (X ∩ orig B R y).card := by
  refine card_le_card_of_injOn (fun x => B.project (.inl x)) ?_ ?_
  · intro x hx
    obtain ⟨nb,hit⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hit,mem_inter.mpr ⟨sub hit,mem_image.mpr ⟨x,nb,rfl⟩⟩⟩
  · intro x _ y hy eq
    exact orig_unique B R regular (sub (mem_filter.mp hy).2) eq

private def originals (X : Finset (B.Point U)) (j : J) : Finset E :=
  (C.body j).biUnion fun y => (targets B X y).biUnion (G.bundle y)

include regular in
private theorem originals_bound (mult : G.mu ≤ μ) {X : Finset (B.Point U)} (sub : X ⊆ R)
    (few : ∀ y, ((X ∩ orig B R y).card:ℝ) ≤ 18*error d)
    (j : J) (size : ((C.body j).card:ℝ) ≤ 1.06*d) :
    ((originals B X j).card:ℝ) ≤ 19.08*μ*d*error d := by
  have local_bound (y : V) : ((targets B X y).biUnion (G.bundle y)).card ≤
      μ * (targets B X y).card := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => μ)
      fun x _ => (G.bundle_le y x).trans mult).trans ?_)
    simp [mul_comm]
  have nn : 0 ≤ error d := by unfold error; positivity
  calc
    _ ≤ ∑ y ∈ C.body j, (((targets B X y).biUnion (G.bundle y)).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _y ∈ C.body j, (μ:ℝ)*(18*error d) := by
      refine sum_le_sum fun y _ => ?_
      apply le_trans (Nat.cast_le.mpr (local_bound y))
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr (targets_card B R regular sub y)).trans (few y)) (Nat.cast_nonneg _)
    _ = (C.body j).card * ((μ:ℝ)*(18*error d)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 1.06*d * ((μ:ℝ)*(18*error d)) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by ring

variable (S : Support C G H A d)

omit [Fintype V] [DecidableEq (B.Point U)] in
private theorem has_original (j : J) (e : ↥A) (z : V ⊕ U)
    (inc : H.Inc z e.val) (hit : B.project z ∈ B.block U j) : ∃ q, S.name q = e := by
  by_cases inside : C.inside z
  · obtain ⟨i,y,hy,rfl⟩ := inside
    exact S.exhaust (S.load i y hy) e inc
  rw [B.outside inside] at hit
  have := (B.mem_block _ _).mp hit
  contradiction

include regular in
theorem orig_bound (mult : G.mu ≤ μ) {X : Finset (B.Point U)} (sub : X ⊆ R)
    (few : ∀ y, ((X ∩ orig B R y).card:ℝ) ≤ 18*error d)
    (j : J) (size : ((C.body j).card:ℝ) ≤ 1.06*d) :
    ((univ.filter fun e => ((S.graph B).a e ∈ X ∧ (S.graph B).b e ∈ B.block U j) ∨
      ((S.graph B).b e ∈ X ∧ (S.graph B).a e ∈ B.block U j)).card:ℝ) ≤
      19.08*μ*d*error d := by
  let keep := univ.filter fun q : G.keptEdges P => q.val ∈ originals B X j
  have cap : (keep.map S.name).card ≤ (originals B X j).card := by
    rw [card_map]
    exact card_le_card_of_injOn Subtype.val (fun q hq => (mem_filter.mp hq).2)
      Subtype.val_injective.injOn
  refine le_trans (Nat.cast_le.mpr ((card_le_card ?_).trans cap))
    (originals_bound B R regular mult sub few j size)
  intro e he
  have hit := (mem_filter.mp he).2
  have fromG : ∃ q, S.name q = e := by
    rcases hit with h | h
    · exact has_original B S j e (H.b e.val) (Or.inr rfl) h.2
    · exact has_original B S j e (H.a e.val) (Or.inl rfl) h.2
  obtain ⟨q,rfl⟩ := fromG
  rw [S.name_a B,S.name_b B] at hit
  refine mem_map.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  have adj : (G.view univ).Adj (G.a q.val) (G.b q.val) :=
    ⟨q.val,mem_univ _,Or.inl ⟨rfl,rfl⟩⟩
  rcases hit with ⟨x,y⟩ | ⟨x,y⟩
  · refine mem_biUnion.mpr ⟨_,(B.preimage j _).mp y,mem_biUnion.mpr ⟨G.a q.val,?_,?_⟩⟩
    · exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr adj.symm,x⟩
    · simp only [Graph.bundle,mem_filter,mem_univ,true_and]
      exact ⟨adj.symm.ne,Or.inr rfl,Or.inl rfl⟩
  · refine mem_biUnion.mpr ⟨_,(B.preimage j _).mp y,mem_biUnion.mpr ⟨G.b q.val,?_,?_⟩⟩
    · exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr adj,x⟩
    · simp only [Graph.bundle,mem_filter,mem_univ,true_and]
      exact ⟨adj.ne,Or.inl rfl,Or.inr rfl⟩

end
end MultiTotal.Prepare
