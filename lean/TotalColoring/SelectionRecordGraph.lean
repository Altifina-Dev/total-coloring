import TotalColoring.SelectionRecord

/-!
# Availability and conflicts from the endpoint neighbourhoods

Y is the set of real vertices. Other ends are private leaves, where
vacancy is always true. Only real ends are tested. The tested sets
below implement the product of the two endpoint vacancies.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]

namespace Incidence

variable (I : Incidence P V C) (Y : Finset V)

/-- The closed neighbourhoods of real vertices are symmetric and stay
inside the real vertices. -/
def closedOn : Prop :=
  ∀ x ∈ Y, ∀ y ∈ I.closed x, y ∈ Y ∧ x ∈ I.closed y

def testedAt (p : P) :=
  (I.ends p ∩ Y).biUnion (fun x => I.observed x (I.colour p))

theorem mem_tested {p q : P} : q ∈ I.testedAt Y p ↔
    ∃ x ∈ I.ends p, x ∈ Y ∧ (x ∈ I.ends q ∨
      (I.colour q = I.colour p ∧ ∃ y ∈ I.closed x, y ∈ I.ends q)) := by
  simp only [testedAt, mem_biUnion, mem_inter, observed, mem_union, incident,
    nearby, family, mem_filter, mem_univ, true_and, and_assoc]

def tests (hc : I.closedOn Y) : Tests P where
  tested := I.testedAt Y
  symm p q hpq := by
    obtain ⟨x, hx, hr, h⟩ := (I.mem_tested Y).mp hpq
    apply (I.mem_tested Y).mpr
    rcases h with hxq | ⟨hcol, y, hy, hyq⟩
    · exact ⟨x, hxq, hr, Or.inl hx⟩
    · have hxy := hc x hr y hy
      exact ⟨y, hyq, hxy.1, Or.inr ⟨hcol.symm, x, hxy.2, hx⟩⟩

theorem respects_tests (hc : I.closedOn Y) (R n : ℕ) :
    I.respects ((I.tests Y hc).schedule R n) := by
  intro p q hpq
  obtain ⟨x, hx, _, h⟩ := (I.mem_tested Y).mp (mem_erase.mp hpq).2
  rcases h with hxq | ⟨hcol, hend⟩
  · exact Or.inl ⟨x, hx, hxq⟩
  · exact Or.inr ⟨hcol, x, hx, hend⟩

theorem available_iff (hc : I.closedOn Y) (R n i : ℕ) (p : P)
    (x : P → PathRecord R) :
    let S := (I.tests Y hc).schedule R n
    S.available i p (S.selected i x) ↔
      ∀ v ∈ I.ends p, v ∈ Y → S.vacant i (I.observed v (I.colour p)) x := by
  constructor
  · intro h v hv hY q hq
    exact h q (mem_biUnion.mpr ⟨v, mem_inter.mpr ⟨hv, hY⟩, hq⟩)
  · intro h q hq
    obtain ⟨v, hmem, hqv⟩ := mem_biUnion.mp hq
    exact h v (mem_inter.mp hmem).1 (mem_inter.mp hmem).2 q hqv

theorem self_tested (p : P) (hreal : ∃ v ∈ I.ends p, v ∈ Y) : p ∈ I.testedAt Y p := by
  obtain ⟨x, hx, hy⟩ := hreal
  exact (I.mem_tested Y).mpr ⟨x, hx, hy, Or.inl hx⟩

end Incidence

namespace Tests

variable (T : Tests P) {R : ℕ}

/-- An attempt survives if the trial succeeds when the path is available
and no other conflicting path attempts in that round. -/
def survived (n i : ℕ) (x : P → PathRecord R) (p : P) : Prop :=
  let S := T.schedule R n
  S.attempt (S.selected i) i x p ∧ ∀ q ∈ S.adj p, ¬ S.attempt (S.selected i) i x q

def accepted (n i : ℕ) (x : P → PathRecord R) (p : P) : Prop :=
  T.survived n i x p ∧ (T.schedule R n).coin i p (x p)

omit [Fintype P] in
theorem selected_succ (n i : ℕ) (x : P → PathRecord R) (p : P) :
    (T.schedule R n).selected (i + 1) x p ↔
    (T.schedule R n).selected i x p ∨ T.accepted n i x p := by
  rw [Schedule.selected]
  simp only [accepted, survived, and_left_comm, and_comm]

omit [Fintype P] in
theorem selected_mono (n : ℕ) (x : P → PathRecord R) (p : P) {i j : ℕ} (hij : i ≤ j) :
    (T.schedule R n).selected i x p → (T.schedule R n).selected j x p := by
  induction j, hij using Nat.le_induction with
  | base => exact id
  | succ k _ ih =>
    intro h
    exact (T.selected_succ n k x p).mpr (Or.inl (ih h))

omit [Fintype P] in
theorem accepted_once (n : ℕ) (x : P → PathRecord R) (p : P) (hself : p ∈ T.tested p)
    {i j : ℕ} (hi : T.accepted n i x p) (hj : T.accepted n j x p) : i = j := by
  have earlier {a b : ℕ} (hab : a < b) (ha : T.accepted n a x p)
      (hb : T.accepted n b x p) : False := by
    have hs := (T.selected_succ n a x p).mpr (Or.inr ha)
    exact hb.1.1.2 p hself (T.selected_mono n x p hab hs)
  exact le_antisymm (le_of_not_gt fun h => earlier h hj hi)
    (le_of_not_gt fun h => earlier h hi hj)

omit [Fintype P] in
theorem no_conflicts (n i : ℕ) (x : P → PathRecord R) (p q : P)
    (hneq : p ≠ q) (hconf : q ∈ T.tested p) :
    ¬ ((T.schedule R n).selected i x p ∧ (T.schedule R n).selected i x q) := by
  induction i with
  | zero => simp [Schedule.selected]
  | succ i ih =>
    rw [T.selected_succ, T.selected_succ]
    rintro ⟨hp | hp, hq | hq⟩
    · exact ih ⟨hp, hq⟩
    · exact hq.1.1.2 p (T.symm p q hconf) hp
    · exact hp.1.1.2 q hconf hq
    · exact hp.1.2 q (mem_erase.mpr ⟨hneq.symm, hconf⟩) hq.1.1

end Tests

end

end TotalColoring.Selection
