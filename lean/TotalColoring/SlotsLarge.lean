import TotalColoring.SlotsOrdinary

/-!
# Unused slots for a large ordinary core

The core has room for every odd column. Its degree bound controls the
row omissions in the Hall problem. The cap for the already chosen vertex
colors and the boundary counts control the column omissions. In particular
the input does not prescribe parity corrections or any unused-slot counts.
-/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability
open CoreAllowances
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

/-- R is the maximum number of equal-color pairs of unused slots per color,
and v is the vertex-color cap. Both can be chosen before the host order. -/
inductive LargeOrdinaryInput (a : CoreAllowances) (L : ℝ) (J : ℕ) : Prop
  | ordinary (shape : C.shape = .ordinary)
      (t : LargeCoreType) (typeBound : t.j ≤ J) (α : ℝ) (small : α ≤ a.η t.j)
      (thin : a.η t.j ≤ 1 / 100) (lower : d + 2 ≤ C.n)
      (upper : (C.n : ℝ) ≤ (L + 2) * d)
      (degree : let _ := C.adj
                ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ))
      (walks : let _ := C.adj
               ∀ x y, (C.n : ℝ) ^ (t.length - 1) / t.j ≤
                 ((C.H.finsetWalkLength t.length x y).card : ℝ))
      (R v : ℕ) (pairs : L + 2 ≤ 2 * R)
      (row : α * (1 + 2 * R : ℕ) ≤ 1 / 100)
      (cap : (v : ℝ) + (1 + 2 * R : ℕ) ≤ error L t.j)
      (boundary : ∀ c, (C.boundaryCount univ c : ℝ) ≤ a.η t.j * d)
      (vertices : ∀ c, C.vertices univ c ≤ v)

/-- Apply the ordinary parity and Hall constructions with the same degree
threshold that is used for applying the prescribed-palette theorem. -/
theorem large_ordinary_slots [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    {a : CoreAllowances} {L : ℝ} {J : ℕ} (enough : a.Enough L J d)
    (input : C.LargeOrdinaryInput a L J) :
    ∃ (unused : Fin C.n → Fin (d + 2)) (available : ∀ x, P.Free (C.inclusion x) (unused x)),
      ({ C with unused, available } : AssignedCore P).Estimates a L J := by
  let _ := C.adj
  obtain ⟨shape, t, typeBound, α, small, thin, lower, upper, degree, walks,
    R, v, pairs, row, cap, boundary, vertices⟩ := input
  have d0 : 0 ≤ (d : ℝ) := by positivity
  obtain ⟨z, _, most⟩ := exists_max_image univ (fun x => (C.boundaryColors x).card)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let r := (C.boundaryColors z).card
  have sum := C.boundary_degree exactAt z
  rw [reg (C.inclusion z)] at sum
  have cast : (C.H.degree z : ℝ) + r = d := by exact_mod_cast sum
  have rsmall : (r : ℝ) ≤ α * d := by linarith only [cast, degree z]
  have rbound : (r : ℝ) * (1 + 2 * R : ℕ) ≤ 1 / 100 * d := by
    linarith only [mul_le_mul_of_nonneg_right rsmall
      (Nat.cast_nonneg (α := ℝ) (1 + 2 * R)), mul_le_mul_of_nonneg_right row d0]
  obtain ⟨c, _, count⟩ := exists_max_image univ (C.boundaryCount univ) univ_nonempty
  let b := C.boundaryCount univ c
  have bsmall : (b : ℝ) ≤ a.η t.j * d := boundary c
  have err := (max_le_iff.mp (enough.largeError t typeBound)).2
  have size : C.n ≤ 2 * (d + 2) * R := by
    have le : (C.n : ℝ) ≤ 2 * (d + 2 : ℝ) * R := by
      linarith only [upper, mul_le_mul_of_nonneg_right pairs d0, Nat.cast_nonneg (α := ℝ) R]
    exact_mod_cast le
  have room : (r + 1) * (1 + 2 * R) + (b + v) < C.n := by
    have order : (d : ℝ) + 2 ≤ C.n := by exact_mod_cast lower
    have lt : (r + 1 : ℝ) * (1 + 2 * R : ℕ) + (b + (v : ℝ)) < C.n := by
      linarith only [rbound, cap, err, bsmall, mul_le_mul_of_nonneg_right thin d0, order, d0]
    exact_mod_cast lt
  let budget := 2 * a.η t.j * d + error L t.j
  have col : (b : ℝ) + v + (1 + 2 * R : ℕ) ≤ budget := by
    unfold budget
    linarith only [bsmall, cap, mul_nonneg (a.pos t.j).le d0]
  obtain ⟨u, ok, counts⟩ := C.ordinary_assignment reg exactAt shape (C.fit_of_order lower)
    R r b v size (fun x => most x (mem_univ _)) (fun i => count i (mem_univ _))
    vertices room col budget
  refine ⟨u, ok, .large t typeBound α small ?_ degree ?_ counts⟩
  · change d ≤ C.shape.size
    rw [shape, CoreShape.size, Fintype.card_fin]
    omega
  · intro _ x y _
    change (C.shape.size : ℝ) ^ (t.length - 1) / t.j ≤ _
    rw [shape, CoreShape.size, Fintype.card_fin]
    exact walks x y

end TotalColoring.AssignedCore
