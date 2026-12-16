import Mathlib.Data.Set.Basic

/-! Lemma 2.7. The influence assertion is deterministic. The run carries
the availability decisions as well as the trials and thinning coins.
Locality below is the defining restriction on how the decisions are made. -/

namespace MultiTotal.Rounds

variable {Q : Type*}

/-- A simple conflict path. The set records *all* its objects, so the
freshness test in `step` forbids repetitions. -/
inductive Path (C : Q → Q → Prop) (O : Q → Prop) (s : Q) : Q → Set Q → ℕ → Prop where
  | start (h : O s) : Path C O s s {s} 0
  | step {x y S n} (p : Path C O s x S n) (edge : C x y)
      (fresh : y ∉ S) (live : O y) : Path C O s y (insert y S) (n+1)

variable {C : Q → Q → Prop} {O : Q → Prop} {s x y : Q} {S : Set Q} {m n : ℕ}

def Reach (C : Q → Q → Prop) (O : Q → Prop) (s x : Q) (m : ℕ) :=
  ∃ S n, Path C O s x S n ∧ n ≤ m

theorem Reach.mono (h : Reach C O s x m) (b : m ≤ n) : Reach C O s x n := by
  obtain ⟨S, k, p, l⟩ := h
  exact ⟨S, k, p, l.trans b⟩

theorem Path.truncate (h : Path C O s x S n) (hy : y ∈ S) : Reach C O s y n := by
  induction h with
  | start live =>
    have : y = s := hy
    subst y
    exact ⟨_, _, .start live, le_rfl⟩
  | step p edge fresh live ih =>
    change y = _ ∨ y ∈ _ at hy
    rcases hy with rfl | old
    · exact ⟨_, _, .step p edge fresh live, le_rfl⟩
    · exact (ih old).mono (Nat.le_succ _)

theorem Reach.append (h : Reach C O s x m) (edge : x = y ∨ C x y) (live : O y) :
    Reach C O s y (m+1) := by
  rcases edge with rfl | edge
  · exact h.mono (Nat.le_succ _)
  obtain ⟨S, n, p, l⟩ := h
  by_cases old : y ∈ S
  · exact (p.truncate old).mono (by omega)
  exact ⟨_, _, .step p edge old live, by omega⟩

structure Run (Q : Type*) where
  trial : Q → ℕ → Prop
  coin : Q → ℕ → Prop
  available : Q → ℕ → Prop

namespace Run

variable (a b : Run Q)

def attempt (x : Q) (i : ℕ) : Prop := a.available x i ∧ a.trial x i

def selected (C : Q → Q → Prop) (x : Q) (i : ℕ) : Prop :=
  a.attempt x i ∧ a.coin x i ∧ ∀ y, C y x → ¬a.attempt y i

def live (t : ℕ) (x : Q) : Prop := ∃ i < t, a.trial x i ∨ b.trial x i

def record (C : Q → Q → Prop) (t : ℕ) (x : Q) : Set ℕ × Set ℕ :=
  ({i | i < t ∧ a.attempt x i}, {i | i < t ∧ a.selected C x i})

theorem closed (t : ℕ) (h : ¬∃ i < t, a.trial x i) :
    a.record C t x = (∅, ∅) := by
  apply Prod.ext
  · exact Set.eq_empty_of_forall_notMem fun i hi => h ⟨i, hi.1, hi.2.2⟩
  · exact Set.eq_empty_of_forall_notMem fun i hi => h ⟨i, hi.1, hi.2.1.2⟩

variable {a b} {t : ℕ}

/-- The two runs use the same local availability rule and differ only at s.
The convention here is that C y x means y conflicts with x. -/
structure Pair (C : Q → Q → Prop) (s : Q) (t : ℕ) (a b : Run Q) : Prop where
  same : ∀ x, x ≠ s → ∀ i < t,
    (a.trial x i ↔ b.trial x i) ∧ (a.coin x i ↔ b.coin x i)
  locality : ∀ x i, i < t →
    (∀ y, y = x ∨ C y x → ∀ j < i, a.selected C y j ↔ b.selected C y j) →
    (a.available x i ↔ b.available x i)

theorem influence_round (runs : Pair C s t a b) (i : ℕ) (hi : i < t) (x : Q) :
    (¬Reach C (a.live b t) s x (2*i+1) → (a.attempt x i ↔ b.attempt x i)) ∧
    (¬Reach C (a.live b t) s x (2*i+2) → (a.selected C x i ↔ b.selected C x i)) := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    have start (y : Q) (h : a.live b t y) (n : ℕ)
        (far : ¬Reach C (a.live b t) s y n) : y ≠ s := by
      rintro rfl
      exact far ⟨_, _, .start h, Nat.zero_le _⟩
    have attempts (y : Q) (far : ¬Reach C (a.live b t) s y (2*i+1)) :
        a.attempt y i ↔ b.attempt y i := by
      by_cases live : a.live b t y
      · have avail := runs.locality y i hi (by
          intro z near j lt
          apply (ih j lt (by omega) z).2
          exact fun path => far ((path.mono (show 2*j+2 ≤ 2*i by omega)).append near live))
        exact and_congr avail (runs.same y (start y live _ far) i hi).1
      · exact ⟨fun h => (live ⟨i, hi, Or.inl h.2⟩).elim,
          fun h => (live ⟨i, hi, Or.inr h.2⟩).elim⟩
    refine ⟨attempts x, fun far => ?_⟩
    by_cases live : a.live b t x
    · refine and_congr (attempts x (fun p => far (p.mono (by omega))))
        (and_congr (runs.same x (start x live _ far) i hi).2 ?_)
      exact forall_congr' fun y => forall_congr' fun edge =>
        not_congr (attempts y fun path => far (path.append (Or.inr edge) live))
    · exact ⟨fun h => (live ⟨i, hi, Or.inl h.1.2⟩).elim,
        fun h => (live ⟨i, hi, Or.inr h.1.2⟩).elim⟩

/-- Lemma 2.7. In particular every vertex of the path, including the
changed object itself, must be open in at least one of the runs. -/
theorem influence (runs : Pair C s t a b) (diff : a.record C t x ≠ b.record C t x) :
    Reach C (a.live b t) s x (2*t) := by
  by_contra far
  apply diff
  apply Prod.ext
  · apply Set.ext
    intro i
    exact and_congr_right fun hi => (influence_round runs i hi x).1
      (fun p => far (p.mono (by omega)))
  · apply Set.ext
    intro i
    exact and_congr_right fun hi => (influence_round runs i hi x).2
      (fun p => far (p.mono (by omega)))

end Run
end MultiTotal.Rounds
