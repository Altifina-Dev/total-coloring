import TotalColoring.HostPadding

/-!
# Disjoint virtual subgraphs

Realize a finite family of graphs along disjoint vertex embeddings.
Every neighbor of an embedded vertex belongs to the same image. We
count the incidences on any vertex set by splitting it over the images.
-/

namespace TotalColoring.Host

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {I W : Type} {A : I → Type} (E : ∀ i, A i ↪ W) (J : ∀ i, SimpleGraph (A i))

def Separate : Prop := ∀ i j, ∀ x : A i, ∀ y : A j, E i x = E j y → i = j

def join : SimpleGraph W where
  Adj u v := ∃ i x y, E i x = u ∧ E i y = v ∧ (J i).Adj x y
  symm.symm _ _ h := by
    obtain ⟨i, x, y, hx, hy, adj⟩ := h
    exact ⟨i, y, x, hy, hx, adj.symm⟩
  loopless.irrefl _ h := by
    obtain ⟨i, x, y, hx, hy, adj⟩ := h
    exact adj.ne ((E i).injective (hx.trans hy.symm))

theorem join_at (sep : Separate E) (i : I) (x : A i) (v : W) :
    (join E J).Adj (E i x) v ↔ ∃ y, E i y = v ∧ (J i).Adj x y := by
  constructor
  · rintro ⟨j, a, b, eq, rfl, adj⟩
    obtain rfl := sep _ _ _ _ eq
    obtain rfl := (E _).injective eq
    exact ⟨b, rfl, adj⟩
  · rintro ⟨y, rfl, adj⟩
    exact ⟨i, x, y, rfl, rfl, adj⟩

def pull (U : Finset W) (i : I) := U.preimage (E i) (E i).injective.injOn

theorem pull_card (U : Finset W) (i : I) : (pull E U i).card ≤ U.card := by
  rw [← card_map (E i)]
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
  exact mem_preimage.mp hx

theorem join_degreeTo (sep : Separate E) (U : Finset W) (i : I) (x : A i) :
    degreeTo (join E J) U (E i x) = degreeTo (J i) (pull E U i) x := by
  have eq : U.filter ((join E J).Adj (E i x)) =
      ((pull E U i).filter ((J i).Adj x)).map (E i) := by
    ext v
    rw [mem_filter, join_at E J sep, mem_map]
    constructor
    · rintro ⟨hv, y, rfl, adj⟩
      exact ⟨y, mem_filter.mpr ⟨mem_preimage.mpr hv, adj⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hv, adj⟩ := mem_filter.mp hy
      exact ⟨mem_preimage.mp hv, y, rfl, adj⟩
  rw [degreeTo, eq, card_map]
  rfl

theorem join_degree [Fintype W] [∀ i, Fintype (A i)] (sep : Separate E) (i : I) (x : A i) :
    (join E J).degree (E i x) = (J i).degree x := by
  have eq : (join E J).neighborFinset (E i x) = ((J i).neighborFinset x).map (E i) := by
    ext v
    rw [mem_neighborFinset, join_at E J sep, mem_map]
    simp [and_comm]
  rw [← card_neighborFinset_eq_degree, eq, card_map, card_neighborFinset_eq_degree]

theorem join_degree_zero [Fintype W] {v : W} (outside : ∀ i x, E i x ≠ v) :
    (join E J).degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro u hu
  rw [mem_neighborFinset] at hu
  obtain ⟨i, x, _, hx, _⟩ := hu
  exact outside i x hx

variable [Fintype I]

def inner (U : Finset W) : Finset W := univ.biUnion fun i => (pull E U i).map (E i)

theorem inner_subset (U : Finset W) : inner E U ⊆ U := by
  intro v hv
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
  exact mem_preimage.mp hx

theorem away {U : Finset W} {v : W} (hv : v ∈ U \ inner E U) : ∀ i x, E i x ≠ v := by
  intro i x eq
  subst v
  obtain ⟨yes, no⟩ := mem_sdiff.mp hv
  exact no (mem_biUnion.mpr ⟨i, mem_univ _, mem_map.mpr ⟨x, mem_preimage.mpr yes, rfl⟩⟩)

theorem inner_sum (sep : Separate E) (U : Finset W) (f : W → ℝ) :
    ∑ v ∈ inner E U, f v = ∑ i, ∑ x ∈ pull E U i, f (E i x) := by
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => (pull E U i).map (E i)) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨x, _, rfl⟩ := mem_map.mp hi
    obtain ⟨y, _, eq⟩ := mem_map.mp hj
    exact ne (sep _ _ _ _ eq.symm)
  rw [inner, sum_biUnion dis]
  simp only [sum_map]

theorem join_bound (sep : Separate E) (U : Finset W) {b : ℝ}
    (h : ∀ i, ∑ x ∈ pull E U i, degreeTo (J i) (pull E U i) x ≤ b * (pull E U i).card) :
    ∑ v ∈ U, degreeTo (join E J) U v ≤ b * (inner E U).card := by
  have eq : ∑ v ∈ U, degreeTo (join E J) U v =
      ∑ v ∈ inner E U, degreeTo (join E J) U v := by
    symm
    apply sum_subset (inner_subset E U)
    intro v hv no
    have empty : U.filter ((join E J).Adj v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨i, x, _, hx, _⟩ := (mem_filter.mp hu).2
      exact away E (mem_sdiff.mpr ⟨hv, no⟩) i x hx
    simp [degreeTo, empty]
  have size := inner_sum E sep U (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at size
  rw [eq, inner_sum E sep U, size, mul_sum]
  simp_rw [join_degreeTo E J sep]
  exact sum_le_sum fun i _ => h i

end

end TotalColoring.Host
