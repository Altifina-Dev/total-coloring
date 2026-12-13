import TotalColoring.RestoreCandidates
import TotalColoring.RestoreSimultaneous
import TotalColoring.RestoreCopies
import TotalColoring.RestoreCopyCost
import TotalColoring.RestoreImbalance

/-! Pair deficits on opposite sides in every block before joining
copies. A block then needs exactly its absolute imbalance in
cross-copy incidences, in each copy. -/

namespace TotalColoring.Restore

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] {d t : ℕ}

structure Sides (L Z : K → Finset V) : Prop where
  left : Pairwise fun i j => Disjoint (L i) (L j)
  right : Pairwise fun i j => Disjoint (Z i) (Z j)
  sep : ∀ i j, Disjoint (L i) (Z j)

def cross (H : SimpleGraph (Copies d × V)) [DecidableRel H.Adj] (i : Copies d) (x : V) :=
  ((H.neighborFinset (i,x)).filter fun z => i ≠ z.1).card

structure Filled (G F : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph (Copies d × V)) [DecidableRel H.Adj]
    (L Z : K → Finset V) (q : V → ℕ) (t : ℕ) : Prop where
  reg : H.IsRegularOfDegree t
  within : ∀ i x y, H.Adj (i,x) (i,y) → G.Adj x y ∨
    (¬ F.Adj x y ∧ ∃ k, across (L k) (Z k) (x,y))
  outside : ∀ i j x y, i ≠ j → H.Adj (i,x) (j,y) → x = y
  cost : ∀ i x, ((H.neighborFinset (i,x)).filter fun z =>
    ¬ (i = z.1 ∧ G.Adj x z.2)).card ≤ 2 * q x + 1
  cap : ∀ i x, cross H i x ≤ q x
  total : ∀ i k, ((∑ x ∈ L k ∪ Z k, cross H i x : ℕ) : ℝ) =
    |((∑ x ∈ L k, q x : ℕ) : ℝ) - (∑ x ∈ Z k, q x : ℕ)|

theorem fill (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (L Z : K → Finset V) (q : V → ℕ) {a : ℝ}
    (dp : 0 < d) (td : t ≤ d) (sub : G ≤ F) (low : ∀ x, F.degree x ≤ 2 * d)
    (deg : ∀ x, G.degree x + q x = t) (sides : Sides L Z)
    (size : ∀ k, 8 * (d : ℝ)^2 < (Z k).card * a)
    (near : ∀ k, ∀ z ∈ Z k, a ≤ ((G.neighborFinset z ∩ L k).card : ℝ))
    (sl : ∀ k, (∑ x ∈ L k, q x) ≤ d) (sz : ∀ k, (∑ x ∈ Z k, q x) ≤ d) :
    ∃ (H : SimpleGraph (Copies d × V)) (_ : DecidableRel H.Adj), Filled G F H L Z q t := by
  have bound (z : V) : G.degree z ≤ d := by have := deg z; omega
  have cand (k) := candidates_ok G (L k) (Z k) q bound (size k) (near k) (sl k) (sz k)
  obtain ⟨P, dec, r, le, reg, sums, good, fresh⟩ :=
    simultaneous G F L Z q (fun k => candidates G (L k) (Z k)) sub deg
      sides.left sides.right sides.sep (fun k => (cand k).1) (fun k => (cand k).2.1)
      (fun k => (cand k).2.2.1) low (fun k => (cand k).2.2.2)
  have lim (x : V) : r x ≤ d := by have := deg x; have := le x; omega
  obtain ⟨H, adj, regular, same, other⟩ := copies d dp P r t lim reg
  have eq (i x) : cross H i x = r x := cross_degree H P regular same reg i x
  refine ⟨H, adj, regular, ?_, other, ?_, fun i x => (eq i x).le.trans (le x), ?_⟩
  · intro i x y e
    rcases good x y ((same i x y).mp e) with old | ⟨avoid, k, alt⟩
    · exact .inl old
    · exact .inr ⟨avoid, k, alt.imp_right And.symm⟩
  · intro i x
    refine (copy_cost H P G regular same reg (w := fun z => q z + 1) fresh i x).trans ?_
    have := le x
    omega
  · intro i k
    simp only [eq, sum_union (sides.sep k k), (sums k).1, (sums k).2]
    rcases le_total (∑ x ∈ L k, q x) (∑ x ∈ Z k, q x) with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

end
end TotalColoring.Restore
