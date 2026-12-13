import TotalColoring.SelectionLaw

/-!
# Dependence on earlier rounds of path selection

The state of one path records whether it has already been selected.
Availability can use this state at the path and its neighbours in the
conflict graph. The entire sequence of trial bits and coin bits of a
path lives in one coordinate. An open coordinate permits at least the
trials that succeed there. We allow a larger set of open coordinates.

The locality proof allows many coordinates to change at once. This
supports a coupling of two copies that exchanges coordinates outside
a ball in their common graph of open paths.
-/

namespace TotalColoring.Selection

open Finset

variable {P A : Type*}

/-- Open conflict walks of length at most n, allowing repeated vertices. -/
inductive Link (adj : P → Finset P) (live : P → Prop) : ℕ → P → P → Prop where
  | here {n p} : live p → Link adj live n p p
  | step {n p q r} : live p → q ∈ adj p → Link adj live n q r → Link adj live (n + 1) p r

namespace Link

variable {adj : P → Finset P} {live : P → Prop} {n m : ℕ} {p q r : P}

theorem source (h : Link adj live n p q) : live p := by
  cases h with
  | here hp => exact hp
  | step hp _ _ => exact hp

theorem grow (h : Link adj live n p q) (m : ℕ) : Link adj live (n + m) p q := by
  induction h with
  | here hp => exact here hp
  | step hp he _ ih =>
    rw [Nat.succ_add]
    exact step hp he ih

theorem append (h : Link adj live n p q) (h' : Link adj live m q r) :
    Link adj live (n + m) p r := by
  induction h with
  | @here k p hp => rw [Nat.add_comm]; exact h'.grow k
  | step hp he _ ih =>
    rw [Nat.succ_add]
    exact step hp he (ih h')

theorem reverse (h : Link adj live n p q) (hs : ∀ i j, j ∈ adj i → i ∈ adj j) :
    Link adj live n q p := by
  induction h with
  | here hp => exact here hp
  | step hp he hq ih =>
    exact ih.append (step hq.source (hs _ _ he) (here hp))

end Link

/-- All time dependence is fixed in advance. A local rule for
availability can inspect the selections through the preceding round. -/
structure Schedule (P A : Type*) where
  adj : P → Finset P
  symm : ∀ p q, q ∈ adj p → p ∈ adj q
  opened : P → A → Prop
  trial : ℕ → P → A → Prop
  coin : ℕ → P → A → Prop
  success : ∀ i p a, trial i p a → opened p a
  available : ℕ → P → (P → Prop) → Prop
  local_rule : ∀ i p f g, (f p ↔ g p) → (∀ q ∈ adj p, f q ↔ g q) →
    (available i p f ↔ available i p g)

namespace Schedule

variable (S : Schedule P A)

def attempt (prev : (P → A) → P → Prop) (i : ℕ) (x : P → A) (p : P) : Prop :=
  S.trial i p (x p) ∧ S.available i p (prev x)

def selected : ℕ → (P → A) → P → Prop
  | 0, _, _ => False
  | i + 1, x, p => selected i x p ∨
      (S.attempt (selected i) i x p ∧ S.coin i p (x p) ∧
        ∀ q ∈ S.adj p, ¬ S.attempt (selected i) i x q)

/-- Agreement on every coordinate reached from p through live vertices. -/
def Agree (live : P → Prop) (k : ℕ) (x y : P → A) (p : P) : Prop :=
  ∀ q, Link S.adj live k p q → x q = y q

def Covers (live : P → Prop) (x y : P → A) : Prop :=
  ∀ p, S.opened p (x p) ∨ S.opened p (y p) → live p

def Local (F : (P → A) → P → Prop) (k : ℕ) : Prop :=
  ∀ live x y, S.Covers live x y → ∀ p, S.Agree live k x y p → (F x p ↔ F y p)

theorem attempt_local {F : (P → A) → P → Prop} {k : ℕ} (hF : S.Local F k) (i : ℕ) :
    S.Local (S.attempt F i) (k + 1) := by
  intro live x y hc p ha
  by_cases hp : live p
  · have he := ha p (.here hp)
    have h₀ := hF live x y hc p (fun q h => ha q (h.grow 1))
    have h₁ : ∀ q ∈ S.adj p, F x q ↔ F y q :=
      fun q hq => hF live x y hc q (fun z hz => ha z (.step hp hq hz))
    unfold attempt
    rw [he, S.local_rule i p (F x) (F y) h₀ h₁]
  · have hx : ¬ S.trial i p (x p) := fun h => hp (hc p (.inl (S.success i p _ h)))
    have hy : ¬ S.trial i p (y p) := fun h => hp (hc p (.inr (S.success i p _ h)))
    simp [attempt, hx, hy]

/-- At most two conflict edges per round suffice for all past selections. -/
theorem selected_local (n : ℕ) : S.Local (S.selected n) (2 * n) := by
  induction n with
  | zero =>
    intro live x y hc p ha
    simp [selected]
  | succ i ih =>
    rw [Nat.mul_succ]
    have hat := S.attempt_local ih i
    intro live x y hc p ha
    have h₀ := ih live x y hc p (fun z hz => ha z (hz.grow 2))
    have h₁ := hat live x y hc p (fun z hz => ha z (hz.grow 1))
    rw [selected, selected, h₀]
    by_cases hp : live p
    · have h₂ : (∀ q ∈ S.adj p, ¬ S.attempt (S.selected i) i x q) ↔
          (∀ q ∈ S.adj p, ¬ S.attempt (S.selected i) i y q) :=
        forall_congr' fun q => forall_congr' fun hq =>
          not_congr (hat live x y hc q (fun z hz => ha z (.step hp hq hz)))
      rw [h₁, h₂, ha p (.here hp)]
    · have hx : ¬ S.attempt (S.selected i) i x p :=
        fun h => hp (hc p (.inl (S.success i p _ h.1)))
      simp only [← h₁, hx, false_and, or_false]

/-- The event that no path in a specified family has yet been selected. -/
def vacant (n : ℕ) (U : Finset P) (x : P → A) : Prop := ∀ p ∈ U, ¬ S.selected n x p

def near (live : P → Prop) (k : ℕ) (U : Finset P) (q : P) : Prop :=
  ∃ p ∈ U, Link S.adj live k p q

theorem vacant_congr {live : P → Prop} {x y : P → A} (n : ℕ) (U : Finset P)
    (hc : S.Covers live x y)
    (ha : ∀ q, S.near live (2 * n) U q → x q = y q) :
    S.vacant n U x ↔ S.vacant n U y :=
  forall_congr' fun p => forall_congr' fun hp =>
    not_congr (S.selected_local n live x y hc p (fun q hq => ha q ⟨p, hp, hq⟩))

end Schedule

end TotalColoring.Selection
