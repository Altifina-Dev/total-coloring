import TotalColoring.SlotsBipartitePlan

/-!
# Unused-color assignments in bipartite cores

The vertex coloring remains fixed throughout. Under the local count bounds,
the sum of the absolute discrepancies after vertex coloring is the exact
test for placing unused colors with equal final supports. The tight and
large core constructions both pass the test via their vertex slots.
-/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)
    (A B : Finset (Fin C.n))

/-- The row cap r bounds the boundary degree. The caps b and v apply
separately on either part to boundary hits and vertex colors. The cap p
bounds a single discrepancy. The Hall inequality charges the total number
of correction slots only once per row. -/
structure BipartiteBounds (r b v p : ℕ) (budget : ℝ) : Prop where
  row : ∀ x, (C.boundaryColors x).card ≤ r
  hitA : ∀ c, C.boundaryCount A c ≤ b
  hitB : ∀ c, C.boundaryCount B c ≤ b
  vertexA : ∀ c, C.vertices A c ≤ v
  vertexB : ∀ c, C.vertices B c ≤ v
  correction : ∀ c, (C.discrepancy A B c).natAbs ≤ p
  room : C.halfDiscrepancy A B + (r + 1) * v + (b + v) < min A.card B.card
  cap : (b : ℝ) + v + (p + v : ℕ) ≤ budget

/-- Assign the unused slots on both parts, preserving all vertex and
boundary colors. The result directly supplies the slot-count hypothesis
in the two bipartite cases of the assembly. -/
theorem bipartite_assignment [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    (shape : C.shape = .bipartite A B) (fits : C.shape.fits C.H)
    {r b v p : ℕ} {budget : ℝ} (bounds : C.BipartiteBounds A B r b v p budget)
    (enough : C.halfDiscrepancy A B ≤ ∑ c, C.overlap A B c) (other : ℝ) :
    ∃ (unused : Fin C.n → Fin (d + 2)) (available : ∀ x, P.Free (C.inclusion x) (unused x)),
      ({ C with unused, available } : AssignedCore P).SlotCounts other budget := by
  rw [shape] at fits
  obtain ⟨u, w, left, right, each⟩ := C.bipartite_plan A B reg exactAt fits enough
  obtain ⟨first, second⟩ := C.initial_totals A B reg exactAt fits
  simp only [initialA, initialB, sum_add_distrib, C.sum_vertices] at first second
  have capA (c) : u c ≤ C.correctionsA A B c + v :=
    (each c).1.trans (Nat.add_le_add_left (bounds.vertexB c) _)
  have capB (c) : w c ≤ C.correctionsB A B c + v :=
    (each c).2.1.trans (Nat.add_le_add_left (bounds.vertexA c) _)
  have room := lt_min_iff.mp bounds.room
  obtain ⟨f, hf, fcount⟩ := C.place_on_part A u (C.correctionsA A B) left v r (b + v)
    capA (fun x _ => bounds.row x)
    (fun c => Nat.add_le_add (bounds.hitA c) (bounds.vertexA c)) (by omega)
  obtain ⟨g, hg, gcount⟩ := C.place_on_part B w (C.correctionsB A B) right v r (b + v)
    capB (fun x _ => bounds.row x)
    (fun c => Nat.add_le_add (bounds.hitB c) (bounds.vertexB c)) (by omega)
  obtain ⟨unused, available, countA, countB⟩ :=
    C.combine_parts fits.1 fits.2.1 f g hf hg fcount gcount
  refine ⟨unused, available, ?_⟩
  let D : AssignedCore P := { C with unused, available }
  have eq : D.shape = .bipartite A B := shape
  have multA (c) : D.reserves A c = u c := countA c
  have multB (c) : D.reserves B c = w c := countB c
  change D.SlotCounts other budget
  unfold SlotCounts
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · intro c
    rw [multA, multB]
    exact (each c).2.2
  · refine ⟨b, v, (p + v : ℕ), bounds.cap, ?_⟩
    intro c
    rw [multA]
    have h : C.correctionsA A B c ≤ p := by
      have := bounds.correction c
      unfold correctionsA
      omega
    exact ⟨Nat.cast_le.mpr (bounds.hitA c), Nat.cast_le.mpr (bounds.vertexA c),
      Nat.cast_le.mpr ((capA c).trans (Nat.add_le_add_right h v))⟩
  · refine ⟨b, v, (p + v : ℕ), bounds.cap, ?_⟩
    intro c
    rw [multB]
    have h : C.correctionsB A B c ≤ p := by
      have := bounds.correction c
      unfold correctionsB
      omega
    exact ⟨Nat.cast_le.mpr (bounds.hitB c), Nat.cast_le.mpr (bounds.vertexB c),
      Nat.cast_le.mpr ((capB c).trans (Nat.add_le_add_right h v))⟩

/-- An exact criterion within the stated numerical regime. The forward
direction only uses the equality of the two final support sizes. -/
theorem bipartite_assignment_iff [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    (shape : C.shape = .bipartite A B) (fits : C.shape.fits C.H)
    {r b v p : ℕ} {budget : ℝ} (bounds : C.BipartiteBounds A B r b v p budget)
    (other : ℝ) :
    (∃ (unused : Fin C.n → Fin (d + 2)) (available : ∀ x, P.Free (C.inclusion x) (unused x)),
      ({ C with unused, available } : AssignedCore P).SlotCounts other budget) ↔
      (∑ c, (C.residual A B c).natAbs) ≤ A.card + B.card := by
  constructor
  · rintro ⟨unused, available, counts⟩
    let D : AssignedCore P := { C with unused, available }
    have eq : D.shape = .bipartite A B := shape
    change D.SlotCounts other budget at counts
    unfold SlotCounts at counts
    rw [eq] at counts
    exact D.residual_necessary A B (D.equal_supports A B counts.1)
  · intro small
    have bip : (CoreShape.bipartite A B).fits C.H := shape ▸ fits
    exact C.bipartite_assignment A B reg exactAt shape fits bounds
      ((C.overlap_iff A B reg exactAt bip).mpr small) other

end TotalColoring.AssignedCore
