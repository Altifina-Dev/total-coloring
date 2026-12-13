import TotalColoring.ActualContacts
import TotalColoring.SelectionMenuRows

/-! The constraint graph for Section 8. Additional real vertices are
isolated in this graph. Private leaves have empty closed neighborhoods.
The exterior embedding need not be surjective. -/

namespace TotalColoring.Extraction

open Finset LargeCore Selection
open scoped Classical

variable {V U : Type} [Fintype V] [DecidableEq U]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {w θ : ℝ} {X : Finset V} {T : Finset (Finset V)}

noncomputable def closed (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (θ : ℝ)
    (X : Finset V) (T : Finset (Finset V)) (j : V ↪ U) (Y : Finset U) (u : U) : Finset U :=
  if u ∈ Y then insert u ((X.filter fun y => ∃ x ∈ X, j x = u ∧
    (constraint G d θ X T).Adj x y).map j) else ∅

namespace Contacts

variable (h : Contacts G d w X T) (j : V ↪ U) {Y : Finset U} (incl : ∀ x ∈ X, j x ∈ Y)

include incl in
theorem closed_at (x : V) (hx : x ∈ X) :
    closed G d θ X T j Y (j x) = insert (j x) (((constraint G d θ X T).neighborFinset x).map j) := by
  have eq : X.filter (fun y => ∃ z ∈ X, j z = j x ∧ (constraint G d θ X T).Adj z y) =
      (constraint G d θ X T).neighborFinset x := by
    ext y
    rw [mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨_, z, _, ez, adj⟩
      obtain rfl := j.injective ez
      exact adj
    · intro adj
      exact ⟨adj.2.1, x, hx, rfl, adj⟩
  rw [closed, ite_eq_left (incl x hx), eq]

omit [Fintype V] in
theorem closed_other {u : U} (hu : u ∈ Y) (outside : ∀ x ∈ X, j x ≠ u) :
    closed G d θ X T j Y u = {u} := by
  have emp : X.filter (fun y => ∃ z ∈ X, j z = u ∧ (constraint G d θ X T).Adj z y) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨_, z, hz, eq, _⟩ := mem_filter.mp hy
    exact outside z hz eq
  rw [closed, ite_eq_left hu, emp, map_empty]
  rfl

include incl

omit [Fintype V] in
theorem closed_on (u : U) (hu : u ∈ Y) (v : U) (hv : v ∈ closed G d θ X T j Y u) :
    v ∈ Y ∧ u ∈ closed G d θ X T j Y v := by
  rw [closed, ite_eq_left hu] at hv
  rcases mem_insert.mp hv with rfl | other
  · exact ⟨hu, by simp [closed, hu]⟩
  obtain ⟨y, hy', rfl⟩ := mem_map.mp other
  obtain ⟨hy, x, hx, rfl, adj⟩ := mem_filter.mp hy'
  refine ⟨incl y hy, ?_⟩
  rw [closed, ite_eq_left (incl y hy)]
  exact mem_insert.mpr (.inr (mem_map.mpr
    ⟨x, mem_filter.mpr ⟨hx, y, hy, rfl, adj.symm⟩, rfl⟩))

theorem erased (x : V) (hx : x ∈ X) :
    (closed G d θ X T j Y (j x)).erase (j x) =
      ((constraint G d θ X T).neighborFinset x).map j := by
  rw [closed_at j incl x hx, erase_insert]
  simp

include h

theorem size_closed (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (u : U) :
    ((closed G d θ X T j Y u).card : ℝ) ≤ d + 1 := by
  by_cases hu : u ∈ Y
  · by_cases inside : ∃ x ∈ X, j x = u
    · obtain ⟨x, hx, rfl⟩ := inside
      rw [closed_at j incl x hx]
      have cap := (h.neighbors hd ht pos tiny x).2
      have bound := card_insert_le (j x) (((constraint G d θ X T).neighborFinset x).map j)
      rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at bound
      exact_mod_cast bound.trans (Nat.add_le_add_right cap 1)
    · push Not at inside
      rw [closed_other j hu inside, card_singleton]
      simp
  · simp [closed, hu]
    positivity

/-- Supply precisely the ordered-pair lower bound in MenuData.dense. -/
theorem menu_pairs (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (small : w ^ 2 ≤ 1)
    (large : 4 ≤ w ^ 2 * d) (u : U) (hu : u ∈ Y)
    (high : (1 - w ^ 2 / 100) * d ≤ ((closed G d θ X T j Y u).erase u).card) :
    w ^ 2 * d ^ 2 / 4 ≤ ((nonedges (closed G d θ X T j Y)
      ((closed G d θ X T j Y u).erase u)).card : ℝ) := by
  have inside : ∃ x ∈ X, j x = u := by
    by_contra! no
    rw [closed_other j hu no, erase_singleton, card_empty, Nat.cast_zero] at high
    exact (not_le_of_gt (mul_pos (by linarith only [small]) (show 0 < (d : ℝ) by positivity))) high
  obtain ⟨x, hx, rfl⟩ := inside
  rw [erased j incl x hx] at high ⊢
  rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at high
  refine (h.neighborhood hd ht pos tiny beta small large x high).trans ?_
  let J := constraint G d θ X T
  let f : V × V ↪ U × U := ⟨fun z => (j z.1, j z.2),
    fun _ _ he => Prod.ext (j.injective (congrArg Prod.fst he))
      (j.injective (congrArg Prod.snd he))⟩
  have sub : (missingPairs J (J.neighborFinset x)).map f ⊆
      nonedges (closed G d θ X T j Y) ((J.neighborFinset x).map j) := by
    intro z hz
    obtain ⟨⟨y, v⟩, hpair, rfl⟩ := mem_map.mp hz
    obtain ⟨mem, ne, no⟩ := mem_filter.mp hpair
    obtain ⟨hy, hv⟩ := mem_product.mp mem
    have old := (h.neighbors hd ht pos tiny x).1
    refine mem_nonedges.mpr ⟨mem_map.mpr ⟨y, hy, rfl⟩, mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
    change j v ∉ closed G d θ X T j Y (j y)
    rw [closed_at j incl y (old hy)]
    intro adj
    rcases mem_insert.mp adj with eq | hit
    · exact ne (j.injective eq.symm)
    obtain ⟨w, hw, same⟩ := mem_map.mp hit
    obtain rfl := j.injective same
    exact no ((J.mem_neighborFinset _ _).mp hw)
  have count := card_le_card sub
  rw [card_map] at count
  exact Nat.cast_le.mpr count

end Contacts

end TotalColoring.Extraction
