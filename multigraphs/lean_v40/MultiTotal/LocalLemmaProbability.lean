import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Finite additivity and conditioning

Only finite families of events occur. The underlying space may be arbitrary,
and probabilities are used only on the specified algebra of events.
-/

namespace MultiTotal

open Finset
open scoped Classical
noncomputable section

/-- A finitely additive real-valued probability on an algebra of events. -/
structure Probability (Ω : Type*) where
  event : Set Ω → Prop
  full : event Set.univ
  diff : ∀ {A B}, event A → event B → event (A \ B)
  prob : Set Ω → ℝ
  one : prob Set.univ = 1
  nonneg : ∀ {A}, event A → 0 ≤ prob A
  add : ∀ {A B}, event A → event B → Disjoint A B → prob (A ∪ B) = prob A + prob B

namespace Probability

variable {Ω I : Type*} (P : Probability Ω) {A B : Set Ω}

theorem inter (ha : P.event A) (hb : P.event B) : P.event (A ∩ B) := by
  have eq : A ∩ B = A \ (A \ B) := by ext x; simp
  rw [eq]
  exact P.diff ha (P.diff ha hb)

theorem split (ha : P.event A) (hb : P.event B) :
    P.prob (A \ B) + P.prob (A ∩ B) = P.prob A := by
  have disj : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ h k => h.2 k.2
  have eq : (A \ B) ∪ (A ∩ B) = A := by ext x; simp
  rw [← P.add (P.diff ha hb) (P.inter ha hb) disj, eq]

theorem mono (ha : P.event A) (hb : P.event B) (sub : A ⊆ B) : P.prob A ≤ P.prob B := by
  have eq := P.split hb ha
  rw [Set.inter_eq_right.mpr sub] at eq
  exact eq ▸ le_add_of_nonneg_left (P.nonneg (P.diff hb ha))

/-- The probability of A given B, used only when B has positive probability. -/
def given (A B : Set Ω) : ℝ := P.prob (B ∩ A) / P.prob B

/-- In a null condition the numerator is zero. No hypothesis about the
value of the conditional probability on that condition is required. -/
theorem cross {p : ℝ} (ha : P.event A) (hb : P.event B)
    (h : 0 < P.prob B → P.given A B ≤ p) : P.prob (B ∩ A) ≤ p * P.prob B := by
  by_cases pos : 0 < P.prob B
  · exact (div_le_iff₀ pos).mp (h pos)
  · have zero := le_antisymm (le_of_not_gt pos) (P.nonneg hb)
    rw [zero, mul_zero]
    exact (P.mono (P.inter hb ha) hb Set.inter_subset_left).trans_eq zero

def avoid (E : I → Set Ω) (S : Finset I) : Set Ω := {x | ∀ i ∈ S, x ∉ E i}

variable {E : I → Set Ω}

@[simp] theorem avoid_empty : avoid E ∅ = Set.univ := by ext x; simp [avoid]

theorem avoid_insert {i : I} {S : Finset I} :
    avoid E (insert i S) = avoid E S \ E i := by
  ext x
  simp [avoid, and_comm]

theorem avoid_anti {S T : Finset I} (h : S ⊆ T) : avoid E T ⊆ avoid E S :=
  fun _ hx j hj => hx j (h hj)

theorem event_avoid {J S : Finset I} (meas : ∀ i ∈ J, P.event (E i)) (hs : S ⊆ J) :
    P.event (avoid E S) := by
  induction S using Finset.induction_on with
  | empty => rw [avoid_empty]; exact P.full
  | @insert i S _ ih =>
    rw [avoid_insert]
    obtain ⟨hi, sub⟩ := insert_subset_iff.mp hs
    exact P.diff (ih sub) (meas i hi)

theorem step {S : Finset I} {i : I} {t : ℝ}
    (hs : P.event (avoid E S)) (hi : P.event (E i))
    (h : P.prob (avoid E S ∩ E i) ≤ t * P.prob (avoid E S)) :
    P.prob (avoid E S) * (1 - t) ≤ P.prob (avoid E (insert i S)) := by
  rw [avoid_insert]
  linarith only [P.split hs hi, h]

end Probability
end
end MultiTotal
