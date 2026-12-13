import TotalColoring.RoundPick
import TotalColoring.RestoreMatch
import TotalColoring.RestoreLevels

/-! Section 5. The stage tests include the prescribed sets, the two sides
of each block, individual vertices, neighbourhoods and boundary rows.
A vertex belongs to degree levels only in its own left side. -/

namespace TotalColoring.Stages

open Finset Restore
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype I]

private theorem incidence_budget {d : ℕ} (hd : 2 ≤ d) (p : ℕ) :
    d ^ p + 3 * d + 3 ≤ d ^ (p + 5) := by
  have pos : 0 < d := by omega
  have a := Nat.le_mul_of_pos_right (d ^ p) pos
  have b := Nat.le_mul_of_pos_left d (pow_pos pos p)
  have c := Nat.mul_le_mul_left (d ^ p * d) (Nat.pow_le_pow_left hd 4)
  rw [show p + 5 = (p + 1) + 4 by omega, pow_add, pow_succ]
  omega

private theorem side_few (Y : I → Finset V) (sep : Pairwise fun i j => Disjoint (Y i) (Y j))
    (x : V) : (univ.filter fun i => x ∈ Y i).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  by_contra ne
  exact disjoint_left.mp (sep ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2

private theorem union_bound {A B : Finset (Finset V)} {a b : ℕ}
    (hA : A.card ≤ a) (hB : B.card ≤ b) : (A ∪ B).card ≤ a + b :=
  (card_union_le _ _).trans (Nat.add_le_add hA hB)

theorem family [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y Z : I → Finset V) (X : V → Finset V) (T : Finset (Finset V)) {d N p : ℕ}
    (low : ∀ x, G.degree x ≤ d) (hd : 2 ≤ d) (dn : d ≤ N) (cap : 3003 * N ≤ d ^ 2)
    (sides : Sides Y Z) (left : ∀ i, (Y i).card ≤ 1001 * N)
    (right : ∀ i, (Z i).card ≤ 1001 * N) (sub : ∀ x, X x ⊆ G.neighborFinset x)
    (size : ∀ S ∈ T, S.card ≤ d) (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) :
    ∃ A : Finset (Finset V), Round.Family A d (p + 5) N ∧ T ⊆ A ∧
      (∀ x, G.neighborFinset x ∈ A) ∧ (∀ i, Y i ∈ A) ∧ (∀ i, Z i ∈ A) ∧
      (∀ x, X x ∈ A) ∧ (∀ i, ∀ j < d, level (Y i) X j ∈ A) := by
  let A := univ.filter fun S : Finset V => S ∈ T ∨ (∃ x, {x} = S) ∨
    (∃ x, G.neighborFinset x = S) ∨ (∃ i, Y i = S) ∨ (∃ i, Z i = S) ∨
    (∃ x, X x = S) ∨ (∃ i, ∃ j < d, level (Y i) X j = S)
  have deg (x) : (G.neighborFinset x).card ≤ d := by
    rw [G.card_neighborFinset_eq_degree]
    exact low x
  have limit (S) (hs : S ∈ A) : S.card ≤ 1001 * N := by
    have le : d ≤ 1001 * N := by omega
    rcases (mem_filter.mp hs).2 with h | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨x, rfl⟩ | ⟨i, j, _, rfl⟩
    · exact (size S h).trans le
    · rw [card_singleton]
      omega
    · exact (deg x).trans le
    · exact left i
    · exact right i
    · exact (card_le_card (sub x)).trans ((deg x).trans le)
    · exact (card_filter_le _ _).trans (left i)
  refine ⟨A, ⟨?_, ?_, limit, fun S hs => by have := limit S hs; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let L := univ.filter fun i => x ∈ Y i
    let R := univ.filter fun i => x ∈ Z i
    let U := G.neighborFinset x
    let B := T.filter (fun S => x ∈ S) ∪ {{x}} ∪ U.image (fun y => G.neighborFinset y) ∪
      L.image Y ∪ R.image Z ∪ U.image X ∪
      (L ×ˢ range d).image (fun ij => level (Y ij.1) X ij.2)
    have cover : (A.filter fun S => x ∈ S) ⊆ B := by
      intro S hs
      obtain ⟨ha, hx⟩ := mem_filter.mp hs
      have sym (y : V) (hy : x ∈ G.neighborFinset y) : y ∈ U :=
        (G.mem_neighborFinset x y).mpr ((G.mem_neighborFinset y x).mp hy).symm
      simp only [B, mem_union, mem_image, mem_singleton]
      rcases (mem_filter.mp ha).2 with h | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨y, rfl⟩ | ⟨i, j, hj, rfl⟩
      · exact .inl (.inl (.inl (.inl (.inl (.inl (mem_filter.mpr ⟨h, hx⟩))))))
      · obtain rfl := mem_singleton.mp hx
        exact .inl (.inl (.inl (.inl (.inl (.inr rfl)))))
      · exact .inl (.inl (.inl (.inl (.inr ⟨y, sym y hx, rfl⟩))))
      · exact .inl (.inl (.inl (.inr ⟨i, mem_filter.mpr ⟨mem_univ i, hx⟩, rfl⟩)))
      · exact .inl (.inl (.inr ⟨i, mem_filter.mpr ⟨mem_univ i, hx⟩, rfl⟩))
      · exact .inl (.inr ⟨y, sym y (sub y hx), rfl⟩)
      · exact .inr ⟨(i, j), mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_univ i, (mem_filter.mp hx).1⟩, mem_range.mpr hj⟩, rfl⟩
    have lc : L.card ≤ 1 := side_few Y sides.left x
    have rc : R.card ≤ 1 := side_few Z sides.right x
    have lev : (L ×ˢ range d).card ≤ d := by
      rw [card_product, card_range]
      simpa only [one_mul] using Nat.mul_le_mul_right d lc
    have count : B.card ≤ d ^ p + 1 + d + 1 + 1 + d + d :=
      union_bound (union_bound (union_bound (union_bound (union_bound
        (union_bound (few x) (card_singleton _).le) (card_image_le.trans (deg x)))
        (card_image_le.trans lc)) (card_image_le.trans rc)) (card_image_le.trans (deg x)))
        (card_image_le.trans lev)
    exact (card_le_card cover).trans (count.trans (le_trans (by omega) (incidence_budget hd p)))
  · intro x
    exact mem_filter.mpr ⟨mem_univ _, .inr (.inl ⟨x, rfl⟩)⟩
  · intro S hs
    exact mem_filter.mpr ⟨mem_univ _, .inl hs⟩
  · intro x
    exact mem_filter.mpr ⟨mem_univ _, .inr (.inr (.inl ⟨x, rfl⟩))⟩
  · intro i
    exact mem_filter.mpr ⟨mem_univ _, .inr (.inr (.inr (.inl ⟨i, rfl⟩)))⟩
  · intro i
    exact mem_filter.mpr ⟨mem_univ _, .inr (.inr (.inr (.inr (.inl ⟨i, rfl⟩))))⟩
  · intro x
    exact mem_filter.mpr ⟨mem_univ _, .inr (.inr (.inr (.inr (.inr (.inl ⟨x, rfl⟩)))))⟩
  · intro i j hj
    exact mem_filter.mpr ⟨mem_univ _, .inr (.inr (.inr (.inr (.inr (.inr ⟨i, j, hj, rfl⟩)))))⟩

end TotalColoring.Stages
