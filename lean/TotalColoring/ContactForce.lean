import TotalColoring.SelectionLawMoment
import TotalColoring.SelectionLocalOutcome

/-! Clamp one successful trial in the entire multi-round record.
The event identity includes rate zero. Thinning coins and the other
trials have their original product law. -/

namespace TotalColoring.Selection.BitTable

open Finset
open scoped Classical
noncomputable section

variable {P : Type} [DecidableEq P] {R : ℕ} (B : BitTable P R) (p : P) (i : Fin R)

def force : BitTable P R where
  rate q := if q = p then clampRate (B.rate q) (some i) else B.rate q
  keep := B.keep
  hrate q j := by
    split
    · exact clamp_unit _ (B.hrate q) _ _
    · exact B.hrate q j
  hkeep := B.hkeep

theorem force_else {q : P} (hne : q ≠ p) (a : PathRecord R) :
    (B.force p i).source.atom q a = B.source.atom q a := by
  simp [source, record, Law.tensor, bernoulli, force, hne]

theorem force_here (a : PathRecord R) :
    (if a.1 i = true then B.source.atom p a else 0) =
      B.rate p i * (B.force p i).source.atom p a := by
  have cmp := clamped_mass (B.rate p) (B.hrate p) i a.1
  have mul := congrArg (fun t => t * (bernoulli (B.keep p) (B.hkeep p)).mass a.2) cmp
  simpa only [ite_mul, zero_mul, mul_assoc, source, record, Law.tensor, force, ↓reduceIte,
    clamped] using mul

variable [Fintype P]

theorem force_mass (x : Run P R) :
    (if (x p).1 i = true then B.source.law.mass x else 0) =
      B.rate p i * (B.force p i).source.law.mass x := by
  change (if (x p).1 i = true then ∏ q, B.source.atom q (x q) else 0) =
    B.rate p i * ∏ q, (B.force p i).source.atom q (x q)
  have rest : (∏ q ∈ univ.erase p, (B.force p i).source.atom q (x q)) =
      ∏ q ∈ univ.erase p, B.source.atom q (x q) :=
    prod_congr rfl fun q hq => B.force_else p i (mem_erase.mp hq).1 _
  rw [← mul_prod_erase _ (fun q => B.source.atom q (x q)) (mem_univ p),
    ← mul_prod_erase _ (fun q => (B.force p i).source.atom q (x q)) (mem_univ p),
    rest, ← mul_assoc, ← B.force_here p i (x p), ite_mul, zero_mul]

theorem force_event (E : Run P R → Prop) :
    B.source.law.prob (fun x => (x p).1 i = true ∧ E x) =
      B.rate p i * (B.force p i).source.law.prob E := by
  unfold Law.prob
  rw [mul_sum]
  apply sum_congr (show B.source.law.outcomes = (B.force p i).source.law.outcomes from rfl)
  intro x _
  by_cases hx : E x
  · simpa only [hx, and_true, ↓reduceIte] using B.force_mass p i x
  · simp [hx]

/-- A deletion of a selected path must occur with some successful
trial. An estimate uniform over the forced round therefore suffices. -/
theorem loss_of_forcing (E : Run P R → Prop) {b : ℝ}
    (opens : ∀ x, E x → openBefore R (x p))
    (tails : ∀ i, (B.force p i).source.law.prob E ≤ b) :
    B.source.law.prob E ≤ (∑ i ∈ earlier R R, B.rate p i) * b := by
  refine (B.source.law.finite_cover E (earlier R R)
    (fun i x => (x p).1 i = true ∧ E x) ?_).trans ?_
  · intro x hx
    obtain ⟨j, hj, hj'⟩ := opens x hx
    exact ⟨j, hj, hj', hx⟩
  · rw [sum_mul]
    exact sum_le_sum fun j _ => (B.force_event p j E).trans_le
      (mul_le_mul_of_nonneg_left (tails j) (B.hrate p j).1)

end
end TotalColoring.Selection.BitTable
