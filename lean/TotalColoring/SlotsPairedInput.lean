import TotalColoring.SlotsPaired

/-!
# From common vertex colors to the bipartite slot hypotheses

The boundary discrepancy determines the number of pairs to select.
The vertex multiplicity cap and the shared multiplicities give the two
remaining vertex conditions for the slot construction. The imbalance
of the part sizes is charged to the slack in the boundary estimates.
-/

namespace TotalColoring.AssignedCore

open Finset SimpleGraph Overfull Conformability CoreAllowances
open scoped Classical
open private degrees_across from TotalColoring.SlotsBalance
open private degree_total from TotalColoring.SlotsPairedMatching

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)
    {A B : Finset (Fin C.n)}

/-- This is the numerical condition needed by Paired.vertex_assignment. -/
theorem pairs_needed (bound : ((∑ c, (C.discrepancy A B c).natAbs : ℕ) : ℝ) ≤
    11 / 10 * d + 1 / 100 * (max A.card B.card : ℕ)) :
    100 * C.halfDiscrepancy A B ≤ 55 * d + max A.card B.card := by
  have two : 2 * C.halfDiscrepancy A B ≤ ∑ c, (C.discrepancy A B c).natAbs := by
    unfold halfDiscrepancy
    omega
  have le : 2 * (C.halfDiscrepancy A B : ℝ) ≤
      11 / 10 * d + 1 / 100 * (max A.card B.card : ℕ) :=
    le_trans (by exact_mod_cast two) bound
  exact_mod_cast (show 100 * (C.halfDiscrepancy A B : ℝ) ≤
    55 * d + ((max A.card B.card : ℕ) : ℝ) by
      linarith only [le, Nat.cast_nonneg (α := ℝ) (max A.card B.card)])

private theorem cap_le_error {L : ℝ} (big : 100 ≤ L + 2) (t : LargeCoreType) :
    2 * (⌈40 * (L + 2)⌉₊ : ℝ) ≤ error L t.j := by
  have pos : 0 < t.j := lt_of_lt_of_le (by decide : 0 < 3) (t.long.trans t.short)
  have one : (1 : ℝ) ≤ (t.j : ℝ)^3 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ t.j from pos))
  have k : 0 < L + 2 := by linarith
  have cube : L + 2 ≤ (L + 2)^3 := le_self_pow₀ (by linarith) (by decide)
  unfold error
  linarith only [big, cube, mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ (L + 2)^3),
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 40 * (L + 2))]

private theorem part_balance [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt) (pos : 0 < d)
    (fits : (CoreShape.bipartite A B).fits C.H)
    {K α : ℝ} (nonneg : 0 ≤ α) (small : α ≤ 1 / 100)
    (order : ((max A.card B.card : ℕ) : ℝ) ≤ K * d)
    (degree : let _ := C.adj
              ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ)) :
    max A.card B.card ≤ 2 * min A.card B.card ∧
      (A.card : ℝ) - B.card ≤ α * K * d ∧ (B.card : ℝ) - A.card ≤ α * K * d := by
  let _ := C.adj
  have maxdeg (x) : C.H.degree x ≤ d := by
    have h := (C.boundary_degree exactAt x).trans (reg _)
    omega
  have total := degrees_across C.H A B fits
  have bound (X Y : Finset (Fin C.n)) (le : (X.card : ℝ) ≤ K * d)
      (same : ∑ x ∈ X, C.H.degree x = ∑ y ∈ Y, C.H.degree y) :
      X.card ≤ 2 * Y.card ∧ (X.card : ℝ) - Y.card ≤ α * K * d := by
    have h := (degree_total C.H X maxdeg degree).1
    rw [same] at h
    have up := (degree_total C.H Y maxdeg degree).2
    have cast : ((∑ y ∈ Y, C.H.degree y : ℕ) : ℝ) ≤ (Y.card : ℝ) * d :=
      by exact_mod_cast up
    have step := le_of_mul_le_mul_right (h.trans cast)
      (by exact_mod_cast pos : (0 : ℝ) < d)
    constructor
    · exact_mod_cast (show (X.card : ℝ) ≤ 2 * (Y.card : ℝ) by
        linarith only [step, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) X.card),
          Nat.cast_nonneg (α := ℝ) X.card])
    · linarith only [step, mul_le_mul_of_nonneg_left le nonneg]
  have x := bound A B ((Nat.cast_le.mpr (le_max_left _ _)).trans order) total
  have y := bound B A ((Nat.cast_le.mpr (le_max_right _ _)).trans order) total.symm
  exact ⟨by omega, x.2, y.2⟩

/-- Coverage is provided by Paired.vertex_assignment. The other quantitative
inputs concern the retained graph or the previously colored boundary. -/
theorem large_bipartite_input_of_coverage [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt) (pos : 0 < d)
    {a : CoreAllowances} {L : ℝ} {J : ℕ} (big : 100 ≤ L + 2) (enough : a.Enough L J d)
    (shape : C.shape = .bipartite A B) (fits : C.shape.fits C.H)
    (t : LargeCoreType) (typeBound : t.j ≤ J)
    {α : ℝ} (nonneg : 0 ≤ α) (small : α ≤ a.η t.j) (tiny : a.η t.j ≤ 1 / 100)
    (thin : α * (⌈40 * (L + 2)⌉₊ : ℝ) ≤ 1 / 100)
    (lower : d ≤ min A.card B.card) (order : ((max A.card B.card : ℕ) : ℝ) ≤ (L + 2) * d)
    (degree : let _ := C.adj
              ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ))
    (walks : let _ := C.adj
             ∀ u v, C.shape.admissible u v →
               (C.shape.size : ℝ) ^ (t.length - 1) / t.j ≤
                 ((C.H.finsetWalkLength t.length u v).card : ℝ))
    (left : ∀ c, (C.boundaryCount A c : ℝ) + α * (L + 2) * d ≤ a.η t.j * d)
    (right : ∀ c, (C.boundaryCount B c : ℝ) + α * (L + 2) * d ≤ a.η t.j * d)
    (total : ((∑ c, (C.discrepancy A B c).natAbs : ℕ) : ℝ) ≤
      11 / 10 * d + 1 / 100 * (max A.card B.card : ℕ))
    (cover : Paired.Coverage A B ⌈40 * (L + 2)⌉₊ (C.halfDiscrepancy A B)
      (fun x => P.vertex (C.inclusion x))) :
    C.BipartiteInput a L J := by
  let _ := C.adj
  let b := ⌊a.η t.j * d⌋₊
  let v := ⌈40 * (L + 2)⌉₊
  obtain ⟨ratio, le, ge⟩ := C.part_balance reg exactAt pos
    (show (CoreShape.bipartite A B).fits C.H by rw [← shape]; exact fits)
    nonneg (small.trans tiny) order degree
  have cap := cap_le_error big t
  have err := (max_le_iff.mp (enough.largeError t typeBound)).2
  have bl : (b : ℝ) ≤ a.η t.j * d := Nat.floor_le
    (mul_nonneg (a.pos _).le (Nat.cast_nonneg _))
  have k : 0 ≤ L + 2 := by linarith
  have slack : 0 ≤ α * (L + 2) * d := by positivity
  refine .large A B shape t typeBound α small lower ratio degree walks b v b
    ⟨fun c => Nat.le_floor (by linarith only [left c, slack]),
     fun c => Nat.le_floor (by linarith only [right c, slack]), cover.left, cover.right,
     ?_, total, ?_, thin, ?_, ?_⟩
  · intro c
    apply Nat.le_floor
    have abs : |((C.discrepancy A B c : ℤ) : ℝ)| ≤ a.η t.j * d := by
      unfold discrepancy
      push_cast
      apply abs_le.mpr
      constructor
      · linarith only [le, right c, Nat.cast_nonneg (α := ℝ) (C.boundaryCount A c)]
      · linarith only [ge, left c, Nat.cast_nonneg (α := ℝ) (C.boundaryCount B c)]
    simpa using abs
  · apply C.overlap_of_pairs A B (fun c => min (C.vertices A c) (C.vertices B c))
    · exact cover.common
    · exact fun _ => min_le_left _ _
    · exact fun _ => min_le_right _ _
  · unfold v
    linarith only [bl, cap, err, mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) d)]
  · unfold v
    linarith only [bl, cap]

end TotalColoring.AssignedCore
