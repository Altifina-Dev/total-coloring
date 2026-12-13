import TotalColoring.SelectionRecordGraph

/-!
# Changing future trial and thinning probabilities

Exchange two prefixes of independent record tables. Their trial and
coin cutoffs may differ by one, so a survival event can include the
current trials while excluding the current thinning coins. Swapping
prefixes with the same rates preserves the joint mass.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P : Type*} {R : ℕ}

abbrev Run (P : Type*) (R : ℕ) := P → PathRecord R

def front (k : ℕ) (x y : Fin R → Bool) (i : Fin R) := if i.val < k then x i else y i

def splice (t u : ℕ) (x y : Run P R) : Run P R :=
  fun p => (front t (x p).1 (y p).1, front u (x p).2 (y p).2)

def Past (t u : ℕ) (E : Run P R → Prop) : Prop :=
  ∀ x y, E (splice t u x y) ↔ E x

def Future (t u : ℕ) (E : Run P R → Prop) : Prop :=
  ∀ x y, E (splice t u x y) ↔ E y

namespace BitTable

variable (B C : BitTable P R)

def Agree (t u : ℕ) : Prop :=
  (∀ p (i : Fin R), i.val < t → B.rate p i = C.rate p i) ∧
  (∀ p (i : Fin R), i.val < u → B.keep p i = C.keep p i)

private theorem bits_exchange {r s : Fin R → ℝ} (k : ℕ)
    (h : ∀ i : Fin R, i.val < k → r i = s i) (x y : Fin R → Bool) :
    (∏ i, bitMass (r i) (front k y x i)) * (∏ i, bitMass (s i) (front k x y i)) =
    (∏ i, bitMass (r i) (x i)) * (∏ i, bitMass (s i) (y i)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i.val < k
  · simp [front, hi, h i hi, mul_comm]
  · simp [front, hi]

theorem exchange_atom {t u : ℕ} (h : B.Agree C t u) (x y : Run P R) (p : P) :
    B.source.atom p (splice t u y x p) * C.source.atom p (splice t u x y p) =
      B.source.atom p (x p) * C.source.atom p (y p) := by
  simp only [source, record, Law.tensor, bernoulli, splice]
  rw [mul_mul_mul_comm, bits_exchange t (h.1 p), bits_exchange u (h.2 p), mul_mul_mul_comm]

def swap (t u : ℕ) (z : Run P R × Run P R) := (splice t u z.2 z.1, splice t u z.1 z.2)

theorem swap_twice (t u : ℕ) :
    Function.Involutive (swap (P := P) (R := R) t u) := by
  intro z
  apply Prod.ext <;> funext p <;> apply Prod.ext <;> funext i <;>
    simp only [swap, splice, front] <;> split <;> rfl

variable [Fintype P] [DecidableEq P]

theorem swap_prob {t u : ℕ} (h : B.Agree C t u) (E : Run P R × Run P R → Prop) :
    (B.source.law.tensor C.source.law).prob E =
      (B.source.law.tensor C.source.law).prob (fun z => E (swap t u z)) := by
  classical
  let μ := B.source.law.tensor C.source.law
  have hall (z : Run P R × Run P R) : z ∈ μ.outcomes := by
    simp [μ, Law.tensor, Source.law]
  have hm (z : Run P R × Run P R) : μ.mass (swap t u z) = μ.mass z := by
    simp only [μ, Law.tensor, Source.law, swap]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => B.exchange_atom C h z.1 z.2 p
  change μ.prob E = μ.prob _
  unfold Law.prob
  symm
  apply sum_bij' (fun z _ => swap t u z) (fun z _ => swap t u z)
    (fun _ _ => hall _) (fun _ _ => hall _) (fun _ _ => swap_twice t u _)
    (fun _ _ => swap_twice t u _)
  intro z _
  rw [hm]

theorem agree_prob {t u : ℕ} (h : B.Agree C t u) {E : Run P R → Prop} (he : Past t u E) :
    B.source.law.prob E = C.source.law.prob E := by
  rw [← Law.tensor_first B.source.law C.source.law E, B.swap_prob C h]
  rw [Law.tensor_event _ _ _ (fun _ => True) E (by
    intro x y
    simpa only [true_and, swap] using he y x), Law.prob_true, one_mul]

theorem fresh_independent {t u : ℕ} {E F : Run P R → Prop} (he : Past t u E)
    (hf : Future t u F) :
    B.source.law.prob (fun x => E x ∧ F x) = B.source.law.prob E * B.source.law.prob F := by
  have h : B.Agree B t u := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [← Law.tensor_first B.source.law B.source.law (fun x => E x ∧ F x), B.swap_prob B h]
  rw [Law.tensor_event _ _ _ F E (by
    intro x y
    exact (and_congr (he y x) (hf y x)).trans and_comm), mul_comm]

end BitTable

end

end TotalColoring.Selection
