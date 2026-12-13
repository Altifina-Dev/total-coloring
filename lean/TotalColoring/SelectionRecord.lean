import TotalColoring.SelectionCovarianceBounds
import Mathlib.Data.Fintype.Prod

/-!
# Trial and thinning records for Section 8

One coordinate stores the two independent bit vectors belonging to a
path. A schedule for a prefix of n rounds reads a trial only below n.
The underlying full finite product is common to all these schedules.
Consequently no future opening probabilities are needed for a prefix.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P : Type*} {R : ℕ}

abbrev PathRecord (R : ℕ) := (Fin R → Bool) × (Fin R → Bool)

/-- Indices of the first n trials in a table of R rounds. -/
def earlier (R n : ℕ) : Finset (Fin R) := univ.filter (fun i => i.val < n)

def openBefore (n : ℕ) (a : PathRecord R) : Prop :=
  ∃ i ∈ earlier R n, a.1 i = true

/-- Per-path probabilities are fixed in advance. The bounds on each
prefix below do not require the formula for any later round. -/
structure BitTable (P : Type*) (R : ℕ) where
  rate : P → Fin R → ℝ
  keep : P → Fin R → ℝ
  hrate : ∀ p i, 0 ≤ rate p i ∧ rate p i ≤ 1
  hkeep : ∀ p i, 0 ≤ keep p i ∧ keep p i ≤ 1

namespace BitTable

variable (B : BitTable P R)

def record (p : P) : Law (PathRecord R) :=
  (bernoulli (B.rate p) (B.hrate p)).tensor (bernoulli (B.keep p) (B.hkeep p))

theorem record_outcomes (p : P) : (B.record p).outcomes = univ := by
  ext a
  simp [record, Law.tensor, bernoulli]

def source : Source P (PathRecord R) where
  atom p := (B.record p).mass
  nonneg p a := (B.record p).nonneg a (by rw [record_outcomes]; exact mem_univ _)
  total p := by simpa only [record_outcomes] using (B.record p).total

theorem record_trial (p : P) (i : Fin R) :
    (B.record p).prob (fun a => a.1 i = true) = B.rate p i := by
  exact (Law.tensor_first (bernoulli (B.rate p) (B.hrate p)) (bernoulli (B.keep p) (B.hkeep p))
    (fun x => x i = true)).trans (bernoulli_rate _ _ _)

theorem record_coin (p : P) (i : Fin R) :
    (B.record p).prob (fun a => a.2 i = true) = B.keep p i := by
  unfold record
  rw [Law.tensor_event _ _ _ (fun _ => True) (fun y => y i = true) (by simp)]
  rw [Law.prob_true, one_mul, bernoulli_rate]

/-- Joint probability of prescribed trial and thinning outcomes within
one path, allowing arbitrary unused coordinates. -/
theorem record_pattern (p : P) (U V K L : Finset (Fin R))
    (huv : Disjoint U V) (hkl : Disjoint K L) :
    (B.record p).prob (fun a => pattern U V a.1 ∧ pattern K L a.2) =
      ((∏ i ∈ U, B.rate p i) * ∏ i ∈ V, (1 - B.rate p i)) *
      ((∏ i ∈ K, B.keep p i) * ∏ i ∈ L, (1 - B.keep p i)) := by
  unfold record
  rw [Law.tensor_event _ _ _ (pattern U V) (pattern K L) (fun _ _ => Iff.rfl)]
  rw [bernoulli_pattern _ _ _ _ huv, bernoulli_pattern _ _ _ _ hkl]

theorem record_open_le (p : P) (n : ℕ) :
    (B.record p).prob (openBefore n) ≤ ∑ i ∈ earlier R n, B.rate p i := by
  refine le_trans ((B.record p).finite_cover _ (earlier R n)
    (fun i a => a.1 i = true) (fun _ h => h)) ?_
  exact sum_le_sum fun i _ => (B.record_trial p i).le

variable [Fintype P] [DecidableEq P]

/-- Independent path records give a finite law on complete runs. -/
theorem records_independent (E : P → PathRecord R → Prop) :
    B.source.law.prob (fun x => ∀ p, E p (x p)) = ∏ p, (B.record p).prob (E p) := by
  classical
  unfold Law.prob
  simp only [record_outcomes, Source.law, source]
  rw [Fintype.prod_sum (κ := fun _ => PathRecord R)]
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ p, E p (x p)
  · simp [h]
  · obtain ⟨p, hp⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ p) (by simp [hp])).symm

theorem one_record (p : P) (E : PathRecord R → Prop) :
    B.source.law.prob (fun x => E (x p)) = (B.record p).prob E := by
  classical
  let F (q : P) (a : PathRecord R) := q = p → E a
  have he : (fun x : P → PathRecord R => E (x p)) = (fun x => ∀ q, F q (x q)) := by
    funext x
    simp [F]
  rw [he, records_independent, prod_eq_single p]
  · have hf : F p = E := by funext a; simp [F]
    rw [hf]
  · intro q _ hq
    have hf : F q = (fun _ => True) := by funext a; simp [F, hq]
    rw [hf, Law.prob_true]
  · simp

end BitTable

/-- A path is available when none of the paths in its tested set have
been selected. The tested set can include the path itself. -/
structure Tests (P : Type*) where
  tested : P → Finset P
  symm : ∀ p q, q ∈ tested p → p ∈ tested q

namespace Tests

variable [DecidableEq P] (T : Tests P)

def schedule (R n : ℕ) : Schedule P (PathRecord R) where
  adj p := (T.tested p).erase p
  symm p q h := by
    obtain ⟨hne, hq⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨hne.symm, T.symm p q hq⟩
  opened _ := openBefore n
  trial i _ a := i < n ∧ ∃ j : Fin R, j.val = i ∧ a.1 j = true
  coin i _ a := ∃ j : Fin R, j.val = i ∧ a.2 j = true
  success _ _ _ h := by
    obtain ⟨hi, j, rfl, hj⟩ := h
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hi⟩, hj⟩
  available _ p f := ∀ q ∈ T.tested p, ¬ f q
  local_rule _ p f g hself hadj := by
    apply forall_congr'
    intro q
    apply forall_congr'
    intro hq
    apply not_congr
    by_cases h : q = p
    · exact h.symm ▸ hself
    · exact hadj q (mem_erase.mpr ⟨h, hq⟩)

/-- Truncating the trial schedule leaves every selection through the
cutoff unchanged, pointwise on the same record space. -/
theorem prefix_selected {n k : ℕ} (hn : n ≤ R) (hk : k ≤ n) :
    (T.schedule R n).selected k = (T.schedule R R).selected k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (by omega)
    have ha :
        (T.schedule R n).attempt ((T.schedule R n).selected k) k =
        (T.schedule R R).attempt ((T.schedule R R).selected k) k := by
      rw [prev]
      funext x p
      simp only [Schedule.attempt, schedule, show k < n by omega, show k < R by omega]
    funext x p
    rw [Schedule.selected, Schedule.selected, prev]
    rw [prev] at ha
    rw [ha]
    rfl

theorem prefix_vacant {n : ℕ} (hn : n ≤ R) (U : Finset P) :
    (T.schedule R n).vacant n U = (T.schedule R R).vacant n U := by
  unfold Schedule.vacant
  rw [T.prefix_selected hn le_rfl]

theorem prefix_rate (B : BitTable P R) (n : ℕ) (p : P) :
    B.source.openRate (T.schedule R n) p ≤ ∑ i ∈ earlier R n, B.rate p i := by
  have h := B.record_open_le p n
  unfold Law.prob at h
  rw [B.record_outcomes] at h
  exact h

end Tests

end

end TotalColoring.Selection
