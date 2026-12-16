import MultiCopies.Base

/-!
The names copied from the original graph do not join distinct
slices. Split an induced set of such names over its slices, retaining
the original multiplicities and the same density bound.
-/

namespace MultiTotal.Layers

open Finset
open scoped Classical
noncomputable section

variable {V E F K : Type}

def slice (S : Finset (K × V)) (i : K) : Finset V :=
  S.preimage (put i) (put i).injective.injOn

@[simp] theorem mem_slice (S : Finset (K × V)) (i : K) (x : V) :
    x ∈ slice S i ↔ (i,x) ∈ S := mem_preimage

theorem slice_card_le (S : Finset (K × V)) (i : K) : (slice S i).card ≤ S.card := by
  rw [← card_map (put i)]
  refine card_le_card ?_
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  exact (mem_slice S i x).mp hx

theorem slice_map (S : Finset (K × V)) (i : K) (same : ∀ v ∈ S, v.1 = i) :
    (slice S i).map (put i) = S := by
  ext ⟨j,x⟩
  rw [mem_map_put,mem_slice]
  constructor
  · rintro ⟨rfl,hx⟩
    exact hx
  · intro hx
    have eq : j = i := same (j,x) hx
    exact ⟨eq,eq ▸ hx⟩

theorem slice_card_sum [Fintype K] (S : Finset (K × V)) :
    S.card = ∑ i, (slice S i).card := by
  have eq (i : K) : S.filter (fun v => v.1 = i) = (slice S i).map (put i) := by
    ext ⟨j,x⟩
    rw [mem_filter,mem_map_put,mem_slice]
    change (j,x) ∈ S ∧ j = i ↔ j = i ∧ (i,x) ∈ S
    constructor
    · rintro ⟨hx,rfl⟩
      exact ⟨rfl,hx⟩
    · rintro ⟨rfl,hx⟩
      exact ⟨hx,rfl⟩
  simpa only [eq,card_map,mem_univ,filter_true] using
    (sum_card_fiberwise_eq_card_filter S univ Prod.fst).symm

private theorem bundle_iff [Fintype E] (G : Graph V E) (x y : V) (e : E) :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by simp [Graph.bundle]

private theorem inside_iff [Fintype E] (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ G.inside S ↔ G.a e ∈ S ∧ G.b e ∈ S := by simp [Graph.inside]

variable [Fintype K] [Fintype E] [Fintype F] [DecidableEq K] [DecidableEq E] [DecidableEq F]
    (G : Graph V E) (H : Graph (K × V) F) (A : Finset E)

theorem bundle_copies (i : K) (x y : V) :
    (graph G H).bundle (i,x) (i,y) ∩ copies K F A = (G.bundle x y ∩ A).map (edge F i) := by
  ext e
  rcases e with ⟨j,e⟩ | f
  · rw [mem_inter,bundle_iff,inc_inl,inc_inl,inl_mem_copies,mem_map_edge,
      mem_inter,bundle_iff]
    simp only [ne_eq,Prod.mk.injEq,true_and]
    tauto
  · simp

theorem bundle_copies_card (i : K) (x y : V) :
    ((graph G H).bundle (i,x) (i,y) ∩ copies K F A).card = (G.bundle x y ∩ A).card := by
  rw [bundle_copies,card_map]

theorem bundle_copies_other {i j : K} (h : i ≠ j) (x y : V) :
    (graph G H).bundle (i,x) (j,y) ∩ copies K F A = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro (⟨k,e⟩ | f) he
  · rw [mem_inter,bundle_iff,inc_inl,inc_inl] at he
    exact h (he.1.2.1.1.symm.trans he.1.2.2.1)
  · exact inr_notMem_copies K A f (mem_inter.mp he).2

theorem bundle_copies_other_card {i j : K} (h : i ≠ j) (x y : V) :
    ((graph G H).bundle (i,x) (j,y) ∩ copies K F A).card = 0 := by
  rw [bundle_copies_other G H A h,card_empty]

theorem inside_copies_map (i : K) (Z : Finset V) :
    (graph G H).inside (Z.map (put i)) ∩ copies K F A = (G.inside Z ∩ A).map (edge F i) := by
  ext e
  rcases e with ⟨j,e⟩ | f
  · rw [mem_inter,inside_iff,graph_a_inl,graph_b_inl,mem_map_put,mem_map_put,
      inl_mem_copies,mem_map_edge,mem_inter,inside_iff]
    tauto
  · simp

theorem inside_copies_card (i : K) (Z : Finset V) :
    ((graph G H).inside (Z.map (put i)) ∩ copies K F A).card = (G.inside Z ∩ A).card := by
  rw [inside_copies_map,card_map]

theorem inside_copies_slice (i : K) (S : Finset (K × V)) (same : ∀ v ∈ S, v.1 = i) :
    ((graph G H).inside S ∩ copies K F A).card = (G.inside (slice S i) ∩ A).card := by
  rw [← inside_copies_card G H A i (slice S i),slice_map S i same]

theorem inside_copies_decomp (S : Finset (K × V)) :
    (graph G H).inside S ∩ copies K F A =
      univ.biUnion (fun i => (G.inside (slice S i) ∩ A).map (edge F i)) := by
  ext e
  rcases e with ⟨j,e⟩ | f
  · simp only [mem_inter,inside_iff,graph_a_inl,graph_b_inl,inl_mem_copies,
      mem_biUnion,mem_univ,true_and,mem_map_edge,mem_slice,exists_eq_left']
  · simp

theorem inside_copies_sum (S : Finset (K × V)) :
    ((graph G H).inside S ∩ copies K F A).card =
      ∑ i, (G.inside (slice S i) ∩ A).card := by
  have pair : (↑(univ : Finset K) : Set K).PairwiseDisjoint
      (fun i => (G.inside (slice S i) ∩ A).map (edge F i)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    rintro (⟨k,e⟩ | f) h g
    · exact ne (((mem_map_edge _ _ _ _ _).mp h).1.symm.trans
        ((mem_map_edge _ _ _ _ _).mp g).1)
    · exact inr_notMem_map_edge _ _ _ h
  rw [inside_copies_decomp,card_biUnion pair]
  simp only [card_map]

theorem inside_copies_bound {X : Finset V} {n : ℕ} {c : ℝ}
    (bound : ∀ Z ⊆ X, Z.card ≤ n → 2 * ((G.inside Z ∩ A).card : ℝ) ≤ c * Z.card)
    (S : Finset (K × V)) (sub : S ⊆ univ ×ˢ X) (sm : S.card ≤ n) :
    2 * (((graph G H).inside S ∩ copies K F A).card : ℝ) ≤ c * S.card := by
  rw [inside_copies_sum,slice_card_sum S,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => bound (slice S i) ?_ ((slice_card_le S i).trans sm)
  intro x hx
  exact (mem_product.mp (sub ((mem_slice S i x).mp hx))).2

end
end MultiTotal.Layers
