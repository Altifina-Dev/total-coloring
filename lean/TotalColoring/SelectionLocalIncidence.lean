import TotalColoring.SelectionLocalOutcome

/-!
# Dependency bounds from individual incidences

A conflict uses a real endpoint and a vertex of its closed neighbourhood.
A waiting test follows a tested vertex to an incident path and then one
deletion mask. Following the same incidences backwards bounds the number
of tests reading one record. All path counts exclude zero weights.
-/

namespace TotalColoring.Selection.VacancyData

open Finset

noncomputable section

private theorem union_bound {X Y : Type*} [DecidableEq Y] {s : Finset X} {f : X → Finset Y}
    {a b : ℕ} (size : s.card ≤ a) (rows : ∀ i ∈ s, (f i).card ≤ b) :
    (s.biUnion f).card ≤ a * b := by
  refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right b size))
  simpa only [sum_const, smul_eq_mul] using sum_le_sum rows

variable {P V C I J : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  [DecidableEq C] [Fintype C] {R : ℕ} (D : VacancyData P V C R)
  (mask : P → Finset P) (A : I → Finset V) (U : J → Finset P)

theorem conflict_count {n b : ℕ} (degree : D.degree ≤ n)
    (inc : ∀ v ∈ D.real, (D.graph.incident v ∩ D.active).card ≤ b) (p : P) :
    (D.schedule.adj p ∩ D.active).card ≤ 2 * ((n + 1) * b) := by
  let paths (v : V) := D.graph.incident v ∩ D.active
  have sub : D.schedule.adj p ∩ D.active ⊆
      (D.graph.ends p ∩ D.real).biUnion (fun x => (D.graph.closed x).biUnion paths) := by
    intro q hq
    obtain ⟨hadj, hw⟩ := mem_inter.mp hq
    have ht : q ∈ D.graph.testedAt D.real p := (mem_erase.mp hadj).2
    obtain ⟨x, hx, hr, h⟩ := (D.graph.mem_tested D.real).mp ht
    refine mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨hx, hr⟩, ?_⟩
    obtain ⟨y, hy, he⟩ : ∃ y ∈ D.graph.closed x, y ∈ D.graph.ends q :=
      h.elim (fun h => ⟨x, D.refl x hr, h⟩) And.right
    exact mem_biUnion.mpr ⟨y, hy,
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, hw⟩⟩
  refine (card_le_card sub).trans (union_bound
    ((card_le_card inter_subset_left).trans (D.graph.pair p)) ?_)
  intro x hx
  have h : ((D.graph.closed x).card : ℝ) ≤ n + 1 :=
    (D.size x).trans (add_le_add_left degree 1)
  apply union_bound (by exact_mod_cast h)
  exact fun v hv => inc v (D.closedOn x (mem_inter.mp hx).2 v hv).1

private theorem inspection_left {p : P} {i : I}
    (h : p ∈ D.activeInspection mask A U (.inl i)) :
    ∃ v ∈ A i, ∃ t ∈ D.graph.incident v ∩ D.active, p ∈ mask t ∩ D.active := by
  obtain ⟨h, hp⟩ := mem_inter.mp h
  obtain ⟨t, ht, hm⟩ := mem_biUnion.mp h
  obtain ⟨v, hv, he⟩ := mem_biUnion.mp ht
  by_cases hw : t ∈ D.active
  · rw [activeMask, ite_eq_left hw] at hm
    exact ⟨v, hv, t, mem_inter.mpr ⟨he, hw⟩, mem_inter.mpr ⟨hm, hp⟩⟩
  · simp [activeMask, hw] at hm

theorem inspection_count {n b m u : ℕ} (degree : D.degree ≤ n)
    (inc : ∀ v ∈ D.real, (D.graph.incident v ∩ D.active).card ≤ b)
    (masks : ∀ p ∈ D.active, (mask p ∩ D.active).card ≤ m)
    (sets : ∀ i, A i ⊆ D.real ∧ ((A i).card : ℝ) ≤ D.degree)
    (loads : ∀ j, (U j ∩ D.active).card ≤ u) (i : I ⊕ J) :
    (D.activeInspection mask A U i).card ≤ max (n * (b * m)) u := by
  cases i with
  | inr j => exact (loads j).trans (le_max_right _ _)
  | inl i =>
    have sub : D.activeInspection mask A U (.inl i) ⊆ (A i).biUnion
        (fun v => (D.graph.incident v ∩ D.active).biUnion (fun t => mask t ∩ D.active)) := by
      intro p hp
      obtain ⟨v, hv, t, ht, hm⟩ := D.inspection_left mask A U hp
      exact mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨t, ht, hm⟩⟩
    have hs : (A i).card ≤ n := Nat.cast_le.mp ((sets i).2.trans degree)
    refine (card_le_card sub).trans (le_trans (union_bound hs ?_) (le_max_left _ _))
    intro v hv
    exact union_bound (inc v ((sets i).1 hv)) (fun t ht => masks t (mem_inter.mp ht).2)

variable [Fintype I] [Fintype J]

theorem reader_count {a m u : ℕ} (sets : ∀ i, A i ⊆ D.real)
    (vertices : ∀ v ∈ D.real, (readers univ A v).card ≤ a)
    (masks : ∀ p ∈ D.active, (readers D.active mask p).card ≤ m)
    (loads : ∀ p ∈ D.active, (readers univ U p).card ≤ u)
    (p : P) (hp : p ∈ D.active) :
    (readers univ (D.activeInspection mask A U) p).card ≤ m * (2 * a) + u := by
  classical
  let via (t : P) := (D.graph.ends t ∩ D.real).biUnion (readers univ A)
  let W := (readers D.active mask p).biUnion via
  have sub : readers univ (D.activeInspection mask A U) p ⊆
      W.image Sum.inl ∪ (readers univ U p).image Sum.inr := by
    intro i hi
    have h := (mem_filter.mp hi).2
    cases i with
    | inr j =>
      exact mem_union_right _ (mem_image.mpr
        ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp h).1⟩, rfl⟩)
    | inl i =>
      obtain ⟨v, hv, t, ht, hm⟩ := D.inspection_left mask A U h
      obtain ⟨he, hw⟩ := mem_inter.mp ht
      refine mem_union_left _ (mem_image.mpr ⟨i, ?_, rfl⟩)
      refine mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨hw, (mem_inter.mp hm).1⟩, ?_⟩
      exact mem_biUnion.mpr ⟨v, mem_inter.mpr ⟨(mem_filter.mp he).2, sets i hv⟩,
        mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have left : W.card ≤ m * (2 * a) := by
    apply union_bound (masks p hp)
    intro t _
    exact union_bound ((card_le_card inter_subset_left).trans (D.graph.pair t))
      (fun v hv => vertices v (mem_inter.mp hv).2)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_image_le.trans left) (card_image_le.trans (loads p hp)))

/-- The seven incidence bounds suffice independently of the size of the
graph and the number of paths of weight zero. -/
theorem counts_of_incidence {n b m m' a u u' : ℕ} (degree : D.degree ≤ n)
    (inc : ∀ v ∈ D.real, (D.graph.incident v ∩ D.active).card ≤ b)
    (masks : ∀ p ∈ D.active, (mask p ∩ D.active).card ≤ m)
    (reverseMasks : ∀ p ∈ D.active, (readers D.active mask p).card ≤ m')
    (sets : ∀ i, A i ⊆ D.real ∧ ((A i).card : ℝ) ≤ D.degree)
    (vertices : ∀ v ∈ D.real, (readers univ A v).card ≤ a)
    (loads : ∀ j, (U j ∩ D.active).card ≤ u)
    (reverseLoads : ∀ p ∈ D.active, (readers univ U p).card ≤ u') :
    D.Counts mask A U (2 * ((n + 1) * b)) (max (n * (b * m)) u) (m' * (2 * a) + u') :=
  ⟨fun p _ => D.conflict_count degree inc p,
    D.inspection_count mask A U degree inc masks sets loads,
    D.reader_count mask A U (fun i => (sets i).1) vertices reverseMasks reverseLoads⟩

end

end TotalColoring.Selection.VacancyData
