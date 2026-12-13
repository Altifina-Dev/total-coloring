import TotalColoring.SelectionHistory

/-!
# Covariance of two vacancy events after any number of rounds

Draw two independent runs. Keep the first run on the open ball around
the first family, and exchange the two coordinates outside this ball.
A path is open for this coupling if either run opens it. Thus the ball
does not change during the exchange, which is an involution preserving
the product mass. The first vacancy is preserved, and the second comes
from the independent copy unless an open walk joins the two families.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A Ω : Type*}

theorem Law.prob_close (μ : Law Ω) (E F bad : Ω → Prop)
    (h : ∀ x, ¬ bad x → (E x ↔ F x)) :
    |μ.prob E - μ.prob F| ≤ μ.prob bad := by
  classical
  have aux (U V : Ω → Prop) (hUV : ∀ x, ¬ bad x → U x → V x) :
      μ.prob U ≤ μ.prob V + μ.prob bad := by
    unfold prob
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hm := μ.nonneg x hx
    by_cases hb : bad x
    · by_cases hu : U x <;> by_cases hv : V x <;> simp [hu, hv, hb, hm]
    · by_cases hu : U x
      · simp [hu, hb, hUV x hb hu]
      · by_cases hv : V x <;> simp [hu, hv, hb, hm]
  exact abs_le.mpr ⟨by linarith only [aux F E (fun x hx => (h x hx).mpr)],
    by linarith only [aux E F (fun x hx => (h x hx).mp)]⟩

/-- Each object has its own distribution on a common finite type of
records. It may encode arbitrary dependence within that coordinate. -/
structure Source (P A : Type*) [Fintype A] where
  atom : P → A → ℝ
  nonneg : ∀ p x, 0 ≤ atom p x
  total : ∀ p, ∑ x, atom p x = 1

abbrev Copies (P A : Type*) := (P → A) × (P → A)

namespace Schedule

variable (S : Schedule P A)

def either (z : Copies P A) (p : P) : Prop :=
  S.opened p (z.1 p) ∨ S.opened p (z.2 p)

open scoped Classical in
def exchange (k : ℕ) (U : Finset P) (z : Copies P A) : Copies P A :=
  (fun p => if S.near (S.either z) k U p then z.1 p else z.2 p,
   fun p => if S.near (S.either z) k U p then z.2 p else z.1 p)

theorem exchange_either (k : ℕ) (U : Finset P) (z : Copies P A) :
    S.either (S.exchange k U z) = S.either z := by
  classical
  funext p
  by_cases h : S.near (S.either z) k U p
  · simp [either, exchange, h]
  · simp [either, exchange, h, or_comm]

theorem exchange_involutive (k : ℕ) (U : Finset P) : Function.Involutive (S.exchange k U) := by
  classical
  intro z
  let w := S.exchange k U z
  have he : S.either w = S.either z := S.exchange_either k U z
  change S.exchange k U w = z
  apply Prod.ext <;> funext p <;>
    by_cases h : S.near (S.either z) k U p <;>
    simp only [exchange, he, h, ite_true, ite_false] <;>
    simp [w, exchange, h]

def joined (k : ℕ) (U V : Finset P) (z : Copies P A) : Prop :=
  ∃ p ∈ U, ∃ q ∈ V, Link S.adj (S.either z) k p q

theorem exchange_events (n : ℕ) (U V : Finset P) (z : Copies P A)
    (h : ¬ S.joined (2 * n + 2 * n) U V z) :
    (S.vacant n U (S.exchange (2 * n) U z).1 ∧ S.vacant n V (S.exchange (2 * n) U z).1) ↔
      S.vacant n U z.1 ∧ S.vacant n V z.2 := by
  classical
  have hx (p : P) : S.opened p ((S.exchange (2 * n) U z).1 p) → S.either z p := by
    rw [← S.exchange_either (2 * n) U z]
    exact Or.inl
  have hf := S.vacant_congr (live := S.either z) (x := (S.exchange (2 * n) U z).1)
    (y := z.1) n U (fun p hp => hp.elim (hx p) Or.inl) (fun p hp => by simp [exchange, hp])
  have hg := S.vacant_congr (live := S.either z) (x := (S.exchange (2 * n) U z).1)
    (y := z.2) n V (fun p hp => hp.elim (hx p) Or.inr) (by
      intro r hr
      have hn : ¬ S.near (S.either z) (2 * n) U r := by
        rintro ⟨p, hp, hpr⟩
        obtain ⟨q, hq, hqr⟩ := hr
        exact h ⟨p, hp, q, hq, hpr.append (hqr.reverse S.symm)⟩
      simp [exchange, hn])
  exact and_congr hf hg

end Schedule

namespace Source

variable [Fintype P] [DecidableEq P] [Fintype A] (D : Source P A) (S : Schedule P A)

def law : Law (P → A) where
  outcomes := univ
  mass x := ∏ p, D.atom p (x p)
  nonneg x _ := prod_nonneg fun p _ => D.nonneg p _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ => A) D.atom]
    simp [D.total]

def copies := D.law.tensor D.law

theorem exchange_mass (k : ℕ) (U : Finset P) (z : Copies P A) :
    D.copies.mass (S.exchange k U z) = D.copies.mass z := by
  classical
  unfold copies Law.tensor law
  dsimp only
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hp : S.near (S.either z) k U p
  · simp [Schedule.exchange, hp]
  · simp [Schedule.exchange, hp, mul_comm]

theorem exchange_prob (k : ℕ) (U : Finset P) (E : Copies P A → Prop) :
    D.copies.prob E = D.copies.prob (fun z => E (S.exchange k U z)) := by
  classical
  have hall (z : Copies P A) : z ∈ D.copies.outcomes := by
    simp [copies, Law.tensor, law]
  unfold Law.prob
  symm
  apply sum_bij' (fun z _ => S.exchange k U z) (fun z _ => S.exchange k U z)
    (fun _ _ => hall _) (fun _ _ => hall _) (fun _ _ => S.exchange_involutive k U _)
    (fun _ _ => S.exchange_involutive k U _)
  intro z _
  rw [exchange_mass]

/-- Covariance is bounded by the probability of an open connection
in two independent copies. The walk length is at most four times the
number of rounds, and the bound has no extra length factor. -/
theorem vacancy_covariance (n : ℕ) (U V : Finset P) :
    |D.law.prob (fun x => S.vacant n U x ∧ S.vacant n V x) -
      D.law.prob (S.vacant n U) * D.law.prob (S.vacant n V)| ≤
      D.copies.prob (S.joined (4 * n) U V) := by
  let E (z : Copies P A) := S.vacant n U z.1 ∧ S.vacant n V z.1
  let F (z : Copies P A) := S.vacant n U z.1 ∧ S.vacant n V z.2
  have hE : D.law.prob (fun x => S.vacant n U x ∧ S.vacant n V x) = D.copies.prob E :=
    (D.law.tensor_first D.law _).symm
  have hF : D.law.prob (S.vacant n U) * D.law.prob (S.vacant n V) = D.copies.prob F :=
    (D.law.tensor_event D.law F _ _ (fun _ _ => Iff.rfl)).symm
  rw [hE, hF, D.exchange_prob S (2 * n) U E, show 4 * n = 2 * n + 2 * n by omega]
  exact D.copies.prob_close _ _ _ (S.exchange_events n U V)

end Source

end

end TotalColoring.Selection
