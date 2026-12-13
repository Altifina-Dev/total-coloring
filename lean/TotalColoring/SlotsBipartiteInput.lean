import TotalColoring.SlotsBipartiteTight

/-!
# Bipartite input before choosing unused colors

The local estimates here refer to the regular graph, the already colored
boundary and the fixed vertex colors. The available unused labels in an
AssignedCore are provisional and can be replaced simultaneously on the
two parts. The conclusion has the form required by SlotBoundary.
-/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

/-- Local numerical conditions before assigning the unused colors. The
first bound on sums is the boundary discrepancy estimate. The second
can be obtained from the designated slots or the common vertex pairs. -/
structure BipartiteFresh (A B : Finset (Fin C.n)) (α budget : ℝ) (b v p : ℕ) : Prop where
  hitA : ∀ c, C.boundaryCount A c ≤ b
  hitB : ∀ c, C.boundaryCount B c ≤ b
  vertexA : ∀ c, C.vertices A c ≤ v
  vertexB : ∀ c, C.vertices B c ≤ v
  correction : ∀ c, (C.discrepancy A B c).natAbs ≤ p
  total : ((∑ c, (C.discrepancy A B c).natAbs : ℕ) : ℝ) ≤
    11 / 10 * d + 1 / 100 * (max A.card B.card : ℕ)
  overlap : C.halfDiscrepancy A B ≤ ∑ c, C.overlap A B c
  thin : α * v ≤ 1 / 100
  sparse : (b : ℝ) + 2 * v ≤ 2 / 100 * d
  cap : (b : ℝ) + 2 * v + p ≤ budget

/-- Derive the two Hall margins from retained degrees and the absolute
discrepancy bound. The factor of two between part sizes suffices here. -/
theorem bounds_of_fresh [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt) (pos : 0 < d)
    {A B : Finset (Fin C.n)} {α budget : ℝ} {b v p : ℕ}
    (fresh : C.BipartiteFresh A B α budget b v p)
    (low : 9 / 10 * d ≤ ((min A.card B.card : ℕ) : ℝ))
    (ratio : max A.card B.card ≤ 2 * min A.card B.card)
    (degree : let _ := C.adj
              ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ)) :
    ∃ r : ℕ, C.BipartiteBounds A B r b v p budget := by
  let _ := C.adj
  have dpos : 0 < (d : ℝ) := by exact_mod_cast pos
  have mpos : 0 < min A.card B.card := by
    exact_mod_cast (show 0 < ((min A.card B.card : ℕ) : ℝ) by linarith only [low, dpos])
  obtain ⟨x, _⟩ := card_pos.mp (lt_min_iff.mp mpos).1
  obtain ⟨z, _, most⟩ := exists_max_image univ (fun y => (C.boundaryColors y).card)
    ⟨x, mem_univ _⟩
  let r := (C.boundaryColors z).card
  have sum := C.boundary_degree exactAt z
  rw [reg (C.inclusion z)] at sum
  have cast : (C.H.degree z : ℝ) + r = d := by exact_mod_cast sum
  have row : (r : ℝ) ≤ α * d := by linarith only [cast, degree z]
  have rv : (r : ℝ) * v ≤ 1 / 100 * d := by
    linarith only [mul_le_mul_of_nonneg_right row (Nat.cast_nonneg (α := ℝ) v),
      mul_le_mul_of_nonneg_right fresh.thin dpos.le]
  have two : 2 * C.halfDiscrepancy A B ≤ ∑ c, (C.discrepancy A B c).natAbs := by
    unfold halfDiscrepancy
    omega
  have half : 2 * (C.halfDiscrepancy A B : ℝ) ≤
      11 / 10 * d + 1 / 100 * (max A.card B.card : ℕ) :=
    le_trans (by exact_mod_cast two) fresh.total
  have ratio' : ((max A.card B.card : ℕ) : ℝ) ≤ 2 * (min A.card B.card : ℕ) := by
    exact_mod_cast ratio
  refine ⟨r, fun y => most y (mem_univ _), fresh.hitA, fresh.hitB,
    fresh.vertexA, fresh.vertexB, fresh.correction, ?_, ?_⟩
  · have room : (C.halfDiscrepancy A B : ℝ) + (r + 1 : ℝ) * v + (b + (v : ℝ)) <
        (min A.card B.card : ℕ) := by
      linarith only [low, ratio', dpos, half, rv, fresh.sparse]
    exact_mod_cast room
  · push_cast
    linarith only [fresh.cap]

/-- These two alternatives do not require any final unused-color counts. -/
inductive BipartiteInput (a : CoreAllowances) (L : ℝ) (J : ℕ) : Prop
  | tight (A B : Finset (Fin C.n)) (shape : C.shape = .bipartite A B)
      (σ : ℝ) (nonneg : 0 ≤ σ) (small : 101 * σ ≤ a.μ)
      (lower : (1 - 100 * σ) * d ≤ ((min A.card B.card : ℕ) : ℝ))
      (upper : ((max A.card B.card : ℕ) : ℝ) ≤ (1 + 100 * σ) * d)
      (degree : let _ := C.adj
                ∀ x, (1 - a.μ) * d ≤ (C.H.degree x : ℝ))
      (b v p : ℕ) (fresh : C.BipartiteFresh A B a.μ (σ * d) b v p)
  | large (A B : Finset (Fin C.n)) (shape : C.shape = .bipartite A B)
      (t : LargeCoreType) (typeBound : t.j ≤ J) (α : ℝ) (small : α ≤ a.η t.j)
      (lower : d ≤ min A.card B.card)
      (ratio : max A.card B.card ≤ 2 * min A.card B.card)
      (degree : let _ := C.adj
                ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ))
      (walks : let _ := C.adj
               ∀ u v, C.shape.admissible u v →
                 (C.shape.size : ℝ) ^ (t.length - 1) / t.j ≤
                   ((C.H.finsetWalkLength t.length u v).card : ℝ))
      (b v p : ℕ) (fresh : C.BipartiteFresh A B α
        (2 * a.η t.j * d + CoreAllowances.error L t.j) b v p)

/-- The provisional unused colors have no role in the conditions. -/
theorem bipartite_slots [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt) (fits : C.shape.fits C.H)
    (pos : 0 < d) {a : CoreAllowances} {L : ℝ} {J : ℕ}
    (input : C.BipartiteInput a L J) :
    ∃ (unused : Fin C.n → Fin (d + 2)) (available : ∀ x, P.Free (C.inclusion x) (unused x)),
      ({ C with unused, available } : AssignedCore P).Estimates a L J := by
  have dpos : 0 < (d : ℝ) := by exact_mod_cast pos
  cases input with
  | tight A B shape σ nonneg small lower upper degree b v p fresh =>
    have tiny := mul_le_mul_of_nonneg_right (small.trans a.small) dpos.le
    have low : 9 / 10 * d ≤ ((min A.card B.card : ℕ) : ℝ) := by
      linarith only [lower, tiny, dpos]
    have ratio : max A.card B.card ≤ 2 * min A.card B.card := by
      exact_mod_cast (show ((max A.card B.card : ℕ) : ℝ) ≤ 2 * (min A.card B.card : ℕ) by
        linarith only [low, upper, tiny, dpos])
    obtain ⟨r, bound⟩ := C.bounds_of_fresh reg exactAt pos fresh low ratio degree
    obtain ⟨u, ok, counts⟩ := C.bipartite_assignment A B reg exactAt shape fits bound
      fresh.overlap (101 * σ * d)
    refine ⟨u, ok, .tight σ nonneg small ?_ ?_ degree counts⟩
    · change _ ≤ (C.shape.size : ℝ)
      rw [shape]
      exact lower.trans (Nat.cast_le.mpr ((min_le_left A.card B.card).trans (le_max_left A.card B.card)))
    · change (C.shape.size : ℝ) ≤ _
      rw [shape]
      exact upper
  | large A B shape t typeBound α small lower ratio degree walks b v p fresh =>
    have low : 9 / 10 * d ≤ ((min A.card B.card : ℕ) : ℝ) := by
      linarith only [dpos, (Nat.cast_le.mpr lower : (d : ℝ) ≤ (min A.card B.card : ℕ))]
    obtain ⟨r, bound⟩ := C.bounds_of_fresh reg exactAt pos fresh low ratio degree
    obtain ⟨u, ok, counts⟩ := C.bipartite_assignment A B reg exactAt shape fits bound
      fresh.overlap (2 * a.η t.j * d + CoreAllowances.error L t.j)
    refine ⟨u, ok, .large t typeBound α small ?_ degree walks counts⟩
    change d ≤ C.shape.size
    rw [shape]
    exact (lower.trans (min_le_left _ _)).trans (le_max_left _ _)

end TotalColoring.AssignedCore
