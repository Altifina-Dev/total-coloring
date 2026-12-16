import MultiTotal.LocalLemmaProbability

/-!
# The directed conditional local lemma

Section 2, lemma `lem:lll`. Each event has its own exceptional indices.
All multiplications involving conditional bounds occur after clearing the
condition, so the induction also applies on zero-probability conditions.
-/

namespace MultiTotal.Probability

open Finset
open scoped Classical

variable {Ω I : Type*}

/-- Expose the extra indices one by one. Every invocation of the one-step
estimate is on a strict subset of the final conditioning family. -/
private theorem expose (q : Finset I → ℝ) (t : I → ℝ) (A B : Finset I)
    (disj : Disjoint A B) (ht : ∀ i ∈ A, t i < 1)
    (step : ∀ U ⊂ A ∪ B, ∀ i ∈ A, i ∉ U → q U * (1 - t i) ≤ q (insert i U)) :
    q B * ∏ j ∈ A, (1 - t j) ≤ q (A ∪ B) := by
  suffices ∀ L ⊆ A, q B * ∏ j ∈ L, (1 - t j) ≤ q (L ∪ B) from this A (Subset.refl _)
  intro L sub
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    obtain ⟨ja, la⟩ := insert_subset_iff.mp sub
    have out : j ∉ L ∪ B := fun h =>
      (mem_union.mp h).elim hj (disjoint_left.mp disj ja)
    have strict : L ∪ B ⊂ A ∪ B :=
      ⟨union_subset_union la (Subset.refl _), fun rev => out (rev (mem_union_left _ ja))⟩
    rw [prod_insert hj, mul_comm (1 - t j), ← mul_assoc, insert_union]
    exact (mul_le_mul_of_nonneg_right (ih la) (sub_nonneg.mpr (ht j ja).le)).trans
      (step _ strict j ja out)

variable (P : Probability Ω) (E : I → Set Ω) (J : Finset I) (Γ : I → Finset I)
  (p t : I → ℝ)
  (meas : ∀ i ∈ J, P.event (E i))
  (dep : ∀ i ∈ J, ∀ j ∈ Γ i, j ∈ J ∧ j ≠ i)
  (outside : ∀ i ∈ J, ∀ S ⊆ J, i ∉ S → Disjoint S (Γ i) →
    0 < P.prob (avoid E S) → P.given (E i) (avoid E S) ≤ p i)
  (range_t : ∀ i ∈ J, 0 ≤ t i ∧ t i < 1)
  (budget : ∀ i ∈ J, p i ≤ t i * ∏ j ∈ Γ i, (1 - t j))

include meas dep outside range_t budget

/-- After any set of other events has been avoided, the joint probability
of the next event and the condition is at most its weight times the
probability of that condition. -/
theorem local_bound (S : Finset I) (hs : S ⊆ J) (i : I) (hi : i ∈ J) (out : i ∉ S) :
    P.prob (avoid E S ∩ E i) ≤ t i * P.prob (avoid E S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let A := S ∩ Γ i
    let B := S \ Γ i
    have sa : A ⊆ S := inter_subset_left
    have sb : B ⊆ S := sdiff_subset
    have disj : Disjoint B (Γ i) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    have eq : A ∪ B = S := (union_comm _ _).trans (sdiff_union_inter _ _)
    have hB := P.event_avoid meas (sb.trans hs)
    have cost : P.prob (avoid E B) * ∏ j ∈ A, (1 - t j) ≤ P.prob (avoid E S) := by
      refine le_trans (expose (fun U => P.prob (avoid E U)) t A B
        (disj.symm.mono_left inter_subset_right) (fun j hj => (range_t _ (hs (sa hj))).2)
        ?_) (by rw [eq])
      intro U hu j hj hj'
      rw [eq] at hu
      have sub := hu.1.trans hs
      exact P.step (P.event_avoid meas sub) (meas j (hs (sa hj)))
        (ih U hu sub j (hs (sa hj)) hj')
    have weight (j : I) (hj : j ∈ Γ i) := range_t j (dep i hi j hj).1
    have less : (∏ j ∈ Γ i, (1 - t j)) ≤ ∏ j ∈ A, (1 - t j) :=
      prod_le_prod_of_subset_of_le_one₀ inter_subset_right
        (fun j hj => sub_nonneg.mpr (weight j hj).2.le)
        (fun j hj _ => sub_le_self _ (weight j hj).1)
    calc
      _ ≤ P.prob (avoid E B ∩ E i) :=
        P.mono (P.inter (P.event_avoid meas hs) (meas i hi)) (P.inter hB (meas i hi))
          (fun _ h => ⟨avoid_anti sb h.1, h.2⟩)
      _ ≤ p i * P.prob (avoid E B) :=
        P.cross (meas i hi) hB (outside i hi B (sb.trans hs) (fun h => out (sb h)) disj)
      _ ≤ (t i * ∏ j ∈ A, (1 - t j)) * P.prob (avoid E B) :=
        mul_le_mul_of_nonneg_right
          ((budget i hi).trans (mul_le_mul_of_nonneg_left less (range_t i hi).1)) (P.nonneg hB)
      _ = t i * (P.prob (avoid E B) * ∏ j ∈ A, (1 - t j)) := by rw [mul_assoc, mul_comm _ (P.prob _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left cost (range_t i hi).1

/-- The probability of simultaneous avoidance has the product lower bound. -/
theorem local_product : (∏ i ∈ J, (1 - t i)) ≤ P.prob (avoid E J) := by
  have bound := expose (fun S => P.prob (avoid E S)) t J ∅ (by simp)
    (fun i hi => (range_t i hi).2) (by
      intro U hu i hi ho
      rw [union_empty] at hu
      exact P.step (P.event_avoid meas hu.1) (meas i hi)
        (P.local_bound E J Γ p t meas dep outside range_t budget U hu.1 i hi ho))
  rwa [avoid_empty, P.one, one_mul, union_empty] at bound

/-- Lemma 2.5. Neither symmetry of the exceptional sets nor finiteness of
the probability space is assumed. -/
theorem local_lemma : 0 < P.prob (avoid E J) :=
  (prod_pos (s := J) (f := fun i => 1 - t i)
    (fun i hi => sub_pos.mpr (range_t i hi).2)).trans_le
      (P.local_product E J Γ p t meas dep outside range_t budget)

end MultiTotal.Probability
