import TotalColoring.SelectionRecordExchange

/-!
# Precomputing trial and thinning tables

The trial rate at round i may use all probabilities determined by
earlier records. The thinning probability at i may also use that
round's trial rates. One column of trial rates and then one column
of thinning probabilities can therefore be fixed at each step.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P : Type*} {R : ℕ}

namespace BitTable

variable (B : BitTable P R)

def initial (P : Type*) (R : ℕ) : BitTable P R where
  rate _ _ := 0
  keep _ _ := 0
  hrate _ _ := ⟨le_rfl, zero_le_one⟩
  hkeep _ _ := ⟨le_rfl, zero_le_one⟩

def setTrials (i : Fin R) (q : P → ℝ) (hq : ∀ p, 0 ≤ q p ∧ q p ≤ 1) : BitTable P R where
  rate p j := if j = i then q p else B.rate p j
  keep := B.keep
  hrate p j := by split; exact hq p; exact B.hrate p j
  hkeep := B.hkeep

def setCoins (i : Fin R) (q : P → ℝ) (hq : ∀ p, 0 ≤ q p ∧ q p ≤ 1) : BitTable P R where
  keep p j := if j = i then q p else B.keep p j
  rate := B.rate
  hkeep p j := by split; exact hq p; exact B.hkeep p j
  hrate := B.hrate

theorem Agree.shorten {B C : BitTable P R} {t u i j : ℕ} (h : B.Agree C t u)
    (hi : i ≤ t) (hj : j ≤ u) : B.Agree C i j :=
  ⟨fun p k hk => h.1 p k (hk.trans_le hi), fun p k hk => h.2 p k (hk.trans_le hj)⟩

end BitTable

/-- Two functions for setting the next column, with their actual
information cutoffs. -/
structure Recipe (P : Type*) (R : ℕ) where
  trial : BitTable P R → P → Fin R → ℝ
  coin : BitTable P R → P → Fin R → ℝ
  trial_unit : ∀ B p i, 0 ≤ trial B p i ∧ trial B p i ≤ 1
  coin_unit : ∀ B p i, 0 ≤ coin B p i ∧ coin B p i ≤ 1
  trial_dep : ∀ (B C : BitTable P R) p (i : Fin R), B.Agree C i.val i.val → trial B p i = trial C p i
  coin_dep : ∀ (B C : BitTable P R) p (i : Fin R), B.Agree C (i.val + 1) i.val → coin B p i = coin C p i

namespace Recipe

variable (F : Recipe P R)

def calibrated (B : BitTable P R) : Prop :=
  ∀ p i, B.rate p i = F.trial B p i ∧ B.keep p i = F.coin B p i

/-- Construct the table by induction, including arbitrary future
columns that have no influence on the already fixed equations. -/
theorem exists_table : ∃ B, F.calibrated B := by
  suffices ∀ n ≤ R, ∃ B : BitTable P R, ∀ p (j : Fin R), j.val < n →
      B.rate p j = F.trial B p j ∧ B.keep p j = F.coin B p j by
    obtain ⟨B, h⟩ := this R le_rfl
    exact ⟨B, fun p i => h p i i.isLt⟩
  intro n hn
  induction n with
  | zero => exact ⟨BitTable.initial P R, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨B, fixed⟩ := ih (by omega)
    let i : Fin R := ⟨n, hn⟩
    let C := B.setTrials i (fun p => F.trial B p i) (fun p => F.trial_unit B p i)
    let D := C.setCoins i (fun p => F.coin C p i) (fun p => F.coin_unit C p i)
    have ne (j : Fin R) (hj : j.val < n) : j ≠ i := fun h =>
      (Nat.ne_of_lt hj) (congrArg Fin.val h)
    have old : B.Agree D n n := by
      constructor
      · intro p j hj; simp [D, C, BitTable.setTrials, BitTable.setCoins, ne j hj]
      · intro p j hj; simp [D, C, BitTable.setTrials, BitTable.setCoins, ne j hj]
    have current : C.Agree D (n + 1) n := by
      constructor
      · exact fun _ _ _ => rfl
      · intro p j hj; simp [D, BitTable.setCoins, ne j hj]
    refine ⟨D, ?_⟩
    intro p j hj
    by_cases h : j.val < n
    · obtain ⟨h₁, h₂⟩ := fixed p j h
      rw [← old.1 p j h, ← old.2 p j h, h₁, h₂]
      exact ⟨F.trial_dep B D p j (old.shorten h.le h.le),
        F.coin_dep B D p j (old.shorten h h.le)⟩
    · have hji : j = i := Fin.ext (by change j.val = n; omega)
      subst j
      rw [← F.trial_dep B D p i old, ← F.coin_dep C D p i current]
      simp [D, C, BitTable.setTrials, BitTable.setCoins]

end Recipe

end

end TotalColoring.Selection
