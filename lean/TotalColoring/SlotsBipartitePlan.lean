import TotalColoring.SlotsBipartiteHall

/-!
# Multiplicities of the bipartite slots

Start with all discrepancy corrections and give each vertex color an
unused slot on the opposite part. There are k too many slots on each part.
We may cancel any k pairs of equal colors across the two parts. Such a
cancellation exists exactly when the total absolute discrepancy after
vertex coloring is at most the order of the core.

The tight-core designation and the large-core matching both supply the
necessary overlap, without prescribing which slots to cancel.
-/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability
open scoped Classical
open private slot_fiber from TotalColoring.SlotsOrdinary

private theorem subcounts {q k : ℕ} (a : Fin q → ℕ) (large : k ≤ ∑ c, a c) :
    ∃ t : Fin q → ℕ, (∑ c, t c) = k ∧ ∀ c, t c ≤ a c := by
  let Y := Σ c, Fin (a c)
  have size : k ≤ (univ : Finset Y).card := by simpa [Y, Fintype.card_sigma] using large
  obtain ⟨S, sub, count⟩ := exists_subset_card_eq size
  refine ⟨fun c => (S.filter fun y => y.1 = c).card, ?_, ?_⟩
  · rw [sum_card_fiberwise_eq_card_filter S univ (fun y : Y => y.1)]
    simpa using count
  · intro c
    rw [← slot_fiber a c]
    exact card_le_card (filter_subset_filter _ sub)

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)
    (A B : Finset (Fin C.n))

noncomputable def correctionsA (c : Fin (d + 2)) := (-C.discrepancy A B c).toNat
noncomputable def correctionsB (c : Fin (d + 2)) := (C.discrepancy A B c).toNat
noncomputable def halfDiscrepancy := (∑ c, (C.discrepancy A B c).natAbs) / 2

noncomputable def initialA (c : Fin (d + 2)) := C.correctionsA A B c + C.vertices B c
noncomputable def initialB (c : Fin (d + 2)) := C.correctionsB A B c + C.vertices A c

noncomputable def overlap (c : Fin (d + 2)) := min (C.initialA A B c) (C.initialB A B c)

noncomputable def residual (c : Fin (d + 2)) : ℤ :=
  C.discrepancy A B c + C.vertices A c - C.vertices B c

/-- The extra unused slots on opposite parts have the same total k. -/
theorem initial_totals [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    (fits : (CoreShape.bipartite A B).fits C.H) :
    (∑ c, C.initialA A B c) = C.halfDiscrepancy A B + A.card ∧
    (∑ c, C.initialB A B c) = C.halfDiscrepancy A B + B.card := by
  obtain ⟨k, total, left, right⟩ :=
    C.correction_totals A B (C.sum_discrepancy reg exactAt A B fits)
  have half : C.halfDiscrepancy A B = k := by unfold halfDiscrepancy; omega
  simp only [initialA, initialB, correctionsA, correctionsB, sum_add_distrib, C.sum_vertices, half]
  exact ⟨left, right⟩

theorem overlap_iff [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    (fits : (CoreShape.bipartite A B).fits C.H) :
    C.halfDiscrepancy A B ≤ ∑ c, C.overlap A B c ↔
      (∑ c, (C.residual A B c).natAbs) ≤ A.card + B.card := by
  have eq : (∑ c, (C.residual A B c).natAbs) + 2 * (∑ c, C.overlap A B c) =
      (∑ c, C.initialA A B c) + ∑ c, C.initialB A B c := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold residual overlap initialA initialB correctionsA correctionsB
    omega
  obtain ⟨left, right⟩ := C.initial_totals A B reg exactAt fits
  omega

/-- Necessity does not require the degree or omission bounds. Equal final
supports identify the residual discrepancy with the unused-color difference. -/
theorem residual_necessary
    (equal : ∀ c, CoreShape.requests C.lists A c = CoreShape.requests C.lists B c) :
    (∑ c, (C.residual A B c).natAbs) ≤ A.card + B.card := by
  have each (c) : (C.residual A B c).natAbs ≤ C.reserves A c + C.reserves B c := by
    have := C.support_identity A c
    have := C.support_identity B c
    have := equal c
    unfold residual discrepancy
    omega
  have sum := sum_le_sum (s := univ) (fun c _ => each c)
  rwa [sum_add_distrib, C.sum_reserves, C.sum_reserves] at sum

/-- In a tight core, each designated correction slot is accounted for
once by its correction and once by the opposite vertex-color contribution. -/
theorem overlap_of_designated (x y : Fin (d + 2) → ℕ)
    (count : C.halfDiscrepancy A B ≤ (∑ c, x c) + ∑ c, y c)
    (left : ∀ c, x c ≤ C.correctionsA A B c ∧ x c ≤ C.vertices A c)
    (right : ∀ c, y c ≤ C.correctionsB A B c ∧ y c ≤ C.vertices B c) :
    C.halfDiscrepancy A B ≤ ∑ c, C.overlap A B c := by
  apply count.trans
  rw [← sum_add_distrib]
  exact sum_le_sum fun c _ => le_min (Nat.add_le_add (left c).1 (right c).2)
    (by rw [add_comm]; exact Nat.add_le_add (right c).1 (left c).2)

/-- The large-core pairs need only supply common vertex-color multiplicities. -/
theorem overlap_of_pairs (pairs : Fin (d + 2) → ℕ)
    (count : C.halfDiscrepancy A B ≤ ∑ c, pairs c)
    (left : ∀ c, pairs c ≤ C.vertices A c) (right : ∀ c, pairs c ≤ C.vertices B c) :
    C.halfDiscrepancy A B ≤ ∑ c, C.overlap A B c := by
  exact count.trans (sum_le_sum fun c _ => le_min
    ((right c).trans (Nat.le_add_left _ _)) ((left c).trans (Nat.le_add_left _ _)))

/-- Cancel equal numbers of slots of each color. This establishes exact
part sizes and the signed correction, with the original upper bounds. -/
theorem bipartite_plan [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    (fits : (CoreShape.bipartite A B).fits C.H)
    (enough : C.halfDiscrepancy A B ≤ ∑ c, C.overlap A B c) :
    ∃ u v : Fin (d + 2) → ℕ, (∑ c, u c) = A.card ∧ (∑ c, v c) = B.card ∧
      ∀ c, u c ≤ C.initialA A B c ∧ v c ≤ C.initialB A B c ∧
        ∃ extra : ℕ, C.vertices A c + u c = C.correctionsA A B c + extra ∧
          C.vertices B c + v c = C.correctionsB A B c + extra := by
  obtain ⟨left, right⟩ := C.initial_totals A B reg exactAt fits
  obtain ⟨t, total, cap⟩ := subcounts (C.overlap A B) enough
  let u c := C.initialA A B c - t c
  let v c := C.initialB A B c - t c
  have minusA (c) : t c ≤ C.initialA A B c := (cap c).trans (min_le_left _ _)
  have minusB (c) : t c ≤ C.initialB A B c := (cap c).trans (min_le_right _ _)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · unfold u
    rw [sum_tsub_distrib univ (fun c _ => minusA c), left, total]
    omega
  · unfold v
    rw [sum_tsub_distrib univ (fun c _ => minusB c), right, total]
    omega
  · intro c
    refine ⟨Nat.sub_le _ _, Nat.sub_le _ _, C.vertices A c + C.vertices B c - t c, ?_⟩
    have mA := minusA c
    have mB := minusB c
    unfold u v
    unfold initialA initialB at *
    unfold correctionsA correctionsB at *
    omega

end TotalColoring.AssignedCore
