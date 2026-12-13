import TotalColoring.RestoreControl
import TotalColoring.RestoreLevels
import TotalColoring.RestoreImbalance

/-! Section 5. The boundary tests in both directions use the same
vertex rows. A vertex can send a request from at most one part and
can receive requests from at most one part per incident row. -/

namespace TotalColoring.Restore

open Finset

variable {V K : Type} [DecidableEq V]

section Family

variable [Fintype K] (U : K → Finset V) (X : V → Finset V)

def boundary := (univ.image fun i => arcs (U i) X) ∪ (univ.image fun i => reverse (U i) X)

theorem arcs_mem_boundary (i : K) : arcs (U i) X ∈ boundary U X :=
  mem_union_left _ (mem_image_of_mem (fun j => arcs (U j) X) (mem_univ i))

theorem reverse_mem_boundary (i : K) : reverse (U i) X ∈ boundary U X :=
  mem_union_right _ (mem_image_of_mem (fun j => reverse (U j) X) (mem_univ i))

private theorem owner_bound (sep : Pairwise fun i j => Disjoint (U i) (U j))
    (T : K → Finset (V × V)) (x : V) (S : Finset V)
    (hit : ∀ i, x ∈ owners (T i) → ∃ y ∈ U i, y ∈ S) :
    ((univ.image T).filter fun P => x ∈ owners P).card ≤ S.card := by
  let I := univ.filter fun i => x ∈ owners (T i)
  have ex (i : ↥I) := hit i.val (mem_filter.mp i.property).2
  let pick (i : ↥I) := (ex i).choose
  have spec (i : ↥I) : pick i ∈ U i.val ∧ pick i ∈ S := (ex i).choose_spec
  rw [filter_image]
  refine card_image_le.trans ?_
  change I.card ≤ S.card
  rw [← card_attach]
  refine card_le_card_of_injOn pick (fun i _ => (spec i).2) ?_
  intro i _ j _ eq
  apply Subtype.ext
  by_contra ne
  exact disjoint_left.mp (sep ne) (spec i).1 (eq.symm ▸ (spec j).1)

variable [Fintype V] {A : Finset (Finset V)} {d p N : ℕ}

theorem boundary_few (sep : Pairwise fun i j => Disjoint (U i) (U j))
    (col : ∀ x, (univ.filter fun y => x ∈ X y).card ≤ d) (x : V) :
    ((boundary U X).filter fun P => x ∈ owners P).card ≤ 1 + d := by
  rw [boundary, filter_union]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · rw [← card_singleton x]
    apply owner_bound U sep
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact ⟨e.1, ((mem_arcs _ _).mp he).1, mem_singleton_self _⟩
  · refine le_trans ?_ (col x)
    apply owner_bound U sep
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨hy, hx⟩ := (mem_reverse _ _).mp he
    exact ⟨e.2, hy, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

theorem boundary_rows (sep : Pairwise fun i j => Disjoint (U i) (U j))
    (size : ∀ i, (U i).card ≤ 1001 * N) (low : ∀ x, (X x).card ≤ d)
    (col : ∀ x, (univ.filter fun y => x ∈ X y).card ≤ d)
    (rows : ∀ i, ∀ x ∈ U i, X x ∈ A ∨ X x = ∅)
    (levels : ∀ i, ∀ j < d, level (U i) X j ∈ A ∨ level (U i) X j = ∅)
    (dn : d ≤ N) (cap : 1001 * N ≤ d ^ 2) (two : 2 ≤ d) (three : 3 ≤ p) :
    Rows A (boundary U X) d p N := by
  have count (i : K) : ∑ x ∈ U i, (X x).card ≤ 1001 * N * d := by
    refine (sum_le_sum (s := U i) (fun x _ => low x)).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (size i)
  have total : ∀ P ∈ boundary U X, P.card ≤ 1001 * N * d := by
    intro P hp
    rcases mem_union.mp hp with hf | hr
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hf
      rw [arcs_card]
      exact count i
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      rw [reverse_card]
      exact count i
  refine ⟨?_, ?_, total, ?_⟩
  · intro P hp
    refine (total P hp).trans ((Nat.mul_le_mul_right d cap).trans ?_)
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) three
  · intro x
    refine (boundary_few U X sep col x).trans ?_
    have aux : d * 2 ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ two
    exact (show 1 + d ≤ d ^ 2 by omega).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro P hp
    rcases mem_union.mp hp with hf | hr
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hf
      apply arcs_measured _ _ (levels i) (fun x _ => low x)
      exact_mod_cast (show d ≤ 1001 * N by omega)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      apply reverse_measured _ _ (rows i)
      exact_mod_cast size i

end Family

theorem boundary_cover [Fintype V] (L Z U : Finset V) (X : V → Finset V)
    {D W : SimpleGraph V} [DecidableRel W.Adj] (sub : W ≤ D)
    (cover : ∀ x ∈ L ∪ Z, ∀ y, D.Adj x y → ¬ across L Z (x, y) → x ∈ U ∧ y ∈ X x) :
    ∀ e : V × V, e.2 ∈ W.neighborFinset e.1 → ¬ across L Z e →
      (e.1 ∈ L ∪ Z → e ∈ arcs U X) ∧ (e.2 ∈ L ∪ Z → e ∈ reverse U X) := by
  rintro ⟨x, y⟩ he h
  have adj : D.Adj x y := sub ((W.mem_neighborFinset x y).mp he)
  have back : ¬ across L Z (y, x) := by
    rintro (a | a)
    · exact h (.inr ⟨a.2, a.1⟩)
    · exact h (.inl ⟨a.2, a.1⟩)
  exact ⟨fun hx => (mem_arcs _ _).mpr (cover x hx y adj h),
    fun hy => (mem_reverse _ _).mpr (cover y hy x adj.symm back)⟩

end TotalColoring.Restore
