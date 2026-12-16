import MultiDivision.OrdinaryParity
import TotalColoring.SlotsTightGroups

/-! Ordinary vertex slots. The classes are independent singletons or
pairs, and the colors are distinct outside the excluded set. The choice
of colors ensures that at least half the odd columns are represented. -/

namespace MultiTotal.Ordinary

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq C] {d : ℕ}

structure Plan (G : SimpleGraph V) (S : Finset V) (T F : Finset C) (d : ℕ) where
  U : Fin (min S.card (d+2)) → Finset V
  slots : Fin (min S.card (d+2)) ↪ C
  inside : ∀ i, U i ⊆ S
  apart : Pairwise fun i j => Disjoint (U i) (U j)
  cover : ∀ x ∈ S, ∃ i, x ∈ U i
  positive : ∀ i, (U i).Nonempty
  small : ∀ i, (U i).card ≤ 2
  pairs : (univ.filter fun i => (U i).card = 2).card = S.card - (d+2)
  independent : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ¬G.Adj x y
  avoid : ∀ i, slots i ∉ F
  half : T.card ≤ 2*(T ∩ univ.map slots).card

private theorem colors [Fintype C] (T F : Finset C) {k : ℕ}
    (enough : k ≤ (univ \ F).card) (half : T.card ≤ 2*(T \ F).card)
    (cap : T.card ≤ 2*k) :
    ∃ slots : Fin k ↪ C, (∀ i, slots i ∉ F) ∧ T.card ≤ 2*(T ∩ univ.map slots).card := by
  obtain ⟨R,sub,count⟩ := exists_subset_card_eq (min_le_left (T \ F).card k)
  have incl : R ⊆ univ \ F :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (sub hx)).2⟩
  obtain ⟨Y,low,high,size⟩ := exists_subsuperset_card_eq incl (by omega : R.card ≤ k) enough
  let e := (equivFinOfCardEq size).symm
  let slots := e.toEmbedding.trans (Function.Embedding.subtype (fun c => c ∈ Y))
  have contains : R ⊆ T ∩ univ.map slots := by
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,low hx⟩
    exact mem_inter.mpr ⟨(mem_sdiff.mp (sub hx)).1,
      mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩⟩
  have := card_le_card contains
  exact ⟨slots,fun i => (mem_sdiff.mp (high (e i).property)).2,by omega⟩

theorem plan [Fintype V] [Fintype C] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T F : Finset C) (size : Fintype.card C = d+2)
    (degree : ∀ x, G.degree x ≤ d) (room : S.card ≤ 2*(d+2))
    (enough : min S.card (d+2) ≤ (univ \ F).card) (half : T.card ≤ 2*(T \ F).card)
    (cap : T.card ≤ 2*S.card) : Nonempty (Plan G S T F d) := by
  let e := (equivFinOfCardEq (rfl : S.card = S.card)).symm
  let j := e.toEmbedding.trans (Function.Embedding.subtype (fun x => x ∈ S))
  let H := G.comap j
  have bound (x) : H.degree x ≤ d := by
    have sub : (H.neighborFinset x).map j ⊆ G.neighborFinset (j x) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hz)
    have h := (card_le_card sub).trans_eq (G.card_neighborFinset_eq_degree _)
    rw [card_map,H.card_neighborFinset_eq_degree] at h
    exact h.trans (degree _)
  obtain ⟨g,onto,two,pairs⟩ := TotalColoring.Tight.groups H bound room
  have all := card_le_univ T
  obtain ⟨slots,avoid,odd⟩ := colors T F enough half (by omega)
  let U := fun i => (univ.filter fun x => g x = i).map j
  refine ⟨⟨U,slots,?_,?_,?_,?_,?_,?_,?_,avoid,odd⟩⟩
  · intro i x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact (e y).property
  · intro i k ne
    apply disjoint_left.mpr
    intro x hi hk
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hi
    obtain ⟨z,hz,eq⟩ := mem_map.mp hk
    have yz := j.injective eq
    subst z
    exact ne ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
  · intro x hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    exact ⟨g y,mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩,congrArg Subtype.val hy⟩⟩
  · intro i
    obtain ⟨x,hx⟩ := onto i
    exact ⟨j x,mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩⟩
  · intro i
    simpa only [U,card_map] using two i
  · simpa only [U,card_map] using pairs
  · intro i x hx y hy adj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact g.valid (show H.Adj a b from adj)
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

end
end MultiTotal.Ordinary
