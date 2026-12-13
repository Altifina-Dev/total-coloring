import TotalColoring.SlotsAssembly

/-!
# Counting the correction slots

At a bipartite core the signed discrepancy summed over all colors is minus
twice the difference of the part sizes. Its positive and negative parts
therefore give an even total number of slots and the two required subtotals.
At an ordinary core the parity of the number of odd supports follows from
the degree sum. These counts precede the matching problems for placing slots.
-/

namespace TotalColoring

open SimpleGraph Finset Overfull Conformability
open scoped Classical

private theorem degrees_across {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (A B : Finset (Fin n)) (fits : (CoreShape.bipartite A B).fits H) :
    ∑ x ∈ A, H.degree x = ∑ y ∈ B, H.degree y := by
  have side (X Y : Finset (Fin n)) (cross : ∀ x ∈ X, ∀ y, H.Adj x y → y ∈ Y) :
      ∑ x ∈ X, H.degree x = ∑ x ∈ X, ∑ y ∈ Y, if H.Adj x y then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    have eq : H.neighborFinset x = Y.filter (H.Adj x) := by
      ext y
      rw [H.mem_neighborFinset, mem_filter]
      exact ⟨fun h => ⟨cross x hx y h, h⟩, And.right⟩
    rw [← H.card_neighborFinset_eq_degree, eq, card_filter]
  have ab : ∀ x ∈ A, ∀ y, H.Adj x y → y ∈ B := by
    intro x hx y adj
    rcases fits.2.2 x y adj with h | h
    · exact h.2
    · exact (Finset.disjoint_left.mp fits.1 hx h.1).elim
  have ba : ∀ y ∈ B, ∀ x, H.Adj y x → x ∈ A := by
    intro y hy x adj
    rcases fits.2.2 y x adj with h | h
    · exact (Finset.disjoint_left.mp fits.1 h.1 hy).elim
    · exact h.2
  rw [side A B ab, side B A ba, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : H.Adj x y
  · simp [h, h.symm]
  · simp [h, show ¬H.Adj y x from fun hy => h hy.symm]

namespace AssignedCore

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

/-- Count the covered vertices by color and then by vertex. -/
theorem sum_boundary (S : Finset (Fin C.n)) :
    ∑ c, C.boundaryCount S c = ∑ x ∈ S, (C.boundaryColors x).card := by
  simp only [boundaryCount, boundaryColors, card_filter]
  rw [sum_comm]

theorem sum_vertices (S : Finset (Fin C.n)) : ∑ c, C.vertices S c = S.card := by
  simp only [vertices, card_filter]
  rw [sum_comm]
  simp

theorem sum_reserves (S : Finset (Fin C.n)) : ∑ c, C.reserves S c = S.card := by
  simp only [reserves, card_filter]
  rw [sum_comm]
  simp

theorem sum_discrepancy [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt) (A B : Finset (Fin C.n))
    (fits : (CoreShape.bipartite A B).fits C.H) :
    ∑ c, C.discrepancy A B c = -2 * ((A.card : ℤ) - B.card) := by
  let _ := C.adj
  have part (S : Finset (Fin C.n)) :
      (∑ c, C.boundaryCount S c) + ∑ x ∈ S, C.H.degree x = S.card * d := by
    rw [C.sum_boundary, add_comm, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, d := sum_congr rfl fun x _ =>
        (C.boundary_degree exactAt x).trans (reg _)
      _ = _ := by simp
  have hA := part A
  have hB := part B
  rw [degrees_across C.H A B fits] at hA
  have both : (∑ c, C.boundaryCount A c) + B.card * d =
      (∑ c, C.boundaryCount B c) + A.card * d := by omega
  have cast := congrArg (Nat.cast : ℕ → ℤ) both
  simp only [discrepancy, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at cast ⊢
  linarith only [cast]

/-- Each unit of negative discrepancy calls for a slot on A, and each
unit of positive discrepancy for a slot on B. No rounding is necessary. -/
theorem correction_totals (A B : Finset (Fin C.n))
    (balance : ∑ c, C.discrepancy A B c = -2 * ((A.card : ℤ) - B.card)) :
    ∃ k : ℕ, (∑ c, (C.discrepancy A B c).natAbs) = 2 * k ∧
      (∑ c, (-C.discrepancy A B c).toNat) + B.card = k + A.card ∧
      (∑ c, (C.discrepancy A B c).toNat) + A.card = k + B.card := by
  let f := C.discrepancy A B
  have total : (∑ c, (f c).natAbs) =
      (∑ c, (-f c).toNat) + ∑ c, (f c).toNat := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c _ => by omega
  have signed : ((∑ c, (f c).toNat : ℕ) : ℤ) - ((∑ c, (-f c).toNat : ℕ) : ℤ) =
      -2 * ((A.card : ℤ) - B.card) := by
    rw [← balance, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by change ((f c).toNat : ℤ) - _ = f c; omega
  refine ⟨(∑ c, (f c).natAbs) / 2, ?_⟩
  unfold f at *
  omega

/-- After designating k correction slots as vertex slots, each part
receives extra unused slots indexed by the other part's extra vertex slots. -/
theorem unused_totals {a b k left right x y : ℕ}
    (l : left + b = k + a) (r : right + a = k + b)
    (designated : x + y = k) (xl : x ≤ left) (yr : y ≤ right)
    (xa : x ≤ a) (yb : y ≤ b) :
    left - x + (b - y) = a ∧ right - y + (a - x) = b := by
  omega

/-- In a large core k pairs have a common vertex color. All correction
slots remain unused slots, and each unpaired vertex adds one across the cut. -/
theorem paired_unused_totals {a b k left right : ℕ}
    (l : left + b = k + a) (r : right + a = k + b) (ka : k ≤ a) (kb : k ≤ b) :
    left + (b - k) = a ∧ right + (a - k) = b := by
  omega

/-- The tight-core construction can split the initial slots in either
way and add opposite vertex and unused slots of the same color. -/
theorem bipartite_rule_of_split (A B : Finset (Fin C.n))
    (assigned : ∀ c, ∃ x y u v p q : ℕ,
      x + u = (-C.discrepancy A B c).toNat ∧ y + v = (C.discrepancy A B c).toNat ∧
      C.vertices A c = x + p ∧ C.vertices B c = y + q ∧
      C.reserves A c = u + q ∧ C.reserves B c = v + p) : C.BipartiteRule A B := by
  intro c
  obtain ⟨x, y, u, v, p, q, xl, yr, va, vb, ua, ub⟩ := assigned c
  exact ⟨p + q, by omega, by omega⟩

/-- Common vertex colors on opposite pairs contribute the same amount
to each side, as do the opposite slots for unmatched vertices. -/
theorem bipartite_rule_of_pairs (A B : Finset (Fin C.n))
    (assigned : ∀ c, ∃ pairs p q : ℕ,
      C.vertices A c = pairs + p ∧ C.vertices B c = pairs + q ∧
      C.reserves A c = (-C.discrepancy A B c).toNat + q ∧
      C.reserves B c = (C.discrepancy A B c).toNat + p) : C.BipartiteRule A B := by
  intro c
  obtain ⟨pairs, p, q, va, vb, ua, ub⟩ := assigned c
  exact ⟨pairs + p + q, by omega, by omega⟩

/-- Number of available vertices after the vertex colors but before
removing the unused colors. -/
noncomputable def afterVertex (c : Fin (d + 2)) : ℕ :=
  C.n - C.boundaryCount univ c - C.vertices univ c

theorem after_vertex_sum [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt) :
    let _ := C.adj
    ∑ c, C.afterVertex c = 2 * C.H.edgeFinset.card + C.n := by
  let _ := C.adj
  have count (c : Fin (d + 2)) :
      C.afterVertex c = CoreShape.requests C.lists univ c + C.reserves univ c := by
    have h := C.support_identity univ c
    rw [card_univ, Fintype.card_fin] at h
    unfold afterVertex
    omega
  have requested : ∑ c, CoreShape.requests C.lists univ c = ∑ x, (C.lists x).card := by
    simp only [CoreShape.requests, card_filter]
    rw [sum_comm]
    simp
  simp_rw [count]
  rw [sum_add_distrib, C.sum_reserves, card_univ, Fintype.card_fin, requested]
  simp_rw [C.row_size reg exactAt]
  rw [C.H.sum_degrees_eq_twice_card_edges]

/-- If the odd supports fit, the remaining unused slots are an even number. -/
theorem ordinary_pair_count [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    (fit : (∑ c, C.afterVertex c % 2) ≤ C.n) :
    ∃ pairs : ℕ, (∑ c, C.afterVertex c % 2) + 2 * pairs = C.n := by
  let _ := C.adj
  have split : (∑ c, C.afterVertex c % 2) + 2 * (∑ c, C.afterVertex c / 2) =
      ∑ c, C.afterVertex c := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => Nat.mod_add_div _ _
  have total := C.after_vertex_sum reg exactAt
  exact ⟨(C.n - (∑ c, C.afterVertex c % 2)) / 2, by omega⟩

end AssignedCore
end TotalColoring
