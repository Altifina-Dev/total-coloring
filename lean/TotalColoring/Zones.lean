import TotalColoring.Encounter
import TotalColoring.Screening

/-! A path has at most one terminal core. The empty set represents
the absence of a terminal core. A cap of at least one is assigned
even there, so the same deletion rule works for every path. -/

namespace TotalColoring.Oriented.System

open Finset Selection
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n : ℕ} {T τ : ℝ} (D : System C S n T τ)

structure Zones (D : System C S n T τ) (b : ℝ) where
  core : V → Finset V
  m : V → ℝ
  k : V → ℕ
  same : ∀ y, ∀ z ∈ core y, core z = core y
  sameCap : ∀ y, ∀ z ∈ core y, k z = k y
  away : ∀ y, Disjoint (core y) S
  size : ∀ y, ((core y).card : ℝ) ≤ 2 * m y
  cut : ∀ j y, ∑ z ∈ core y, ∑ v, D.R j z v ≤ D.t * m y
  positive : ∀ y, 0 < k y
  budget : ∀ y, 3 * D.t * m y ≤ b * k y

namespace Zones

variable {D} {b : ℝ} (Z : D.Zones b)

def sameEnd (q : Trial V C n) := testsAt n q.1 (endsIn (Z.core q.2.2.1))

def cap (q : Trial V C n) := Z.k q.2.2.1

theorem zone_weight (q : Trial V C n) :
    ∑ p ∈ Z.sameEnd q, full S D.weights p ≤ b * Z.cap q := by
  let y := q.2.2.1
  refine le_trans (D.endsIn_bound (η := D.t * Z.m y / 4) (d := 1)
    q.1 (Z.core y) (Z.away y) (Z.size y) ?_ ?_) (Z.budget y)
  · linarith only [Z.cut q.1 y]
  · exact le_of_eq (by ring)

variable {A : Type} (L : Schedule (Trial V C n) A) (r : ℕ) (x : Trial V C n → A)

def survives (q : Trial V C n) := L.screened r encounters Z.sameEnd Z.cap x q

theorem separate (q p : Trial V C n) (hq : Z.survives L r x q)
    (hp : Z.survives L r x p) (ne : p ≠ q) :
    (p.1 = q.1 → Disjoint (visits q) (visits p)) ∧
    ∀ e ∈ jumpsOf q, ∀ i, ¬StoppedWalk.sameEdge e.1 e.2
      (p.2.2.2.2 i).1 (p.2.2.2.2 i).2 := by
  have no : p ∉ encounters q := fun hit => hq.1.2 p hit ne hp.1.1
  rw [mem_encounters] at no
  exact ⟨fun eq => disjoint_left.mpr fun v hq' hp' => no (.inl ⟨eq, v, hq', hp'⟩),
    fun e he i h => no (.inr ⟨e, he, i, h⟩)⟩

open scoped Classical in
theorem capacity (j : C) (y : V) :
    ((testsAt n j (endsIn (Z.core y))).filter (Z.survives L r x)).card ≤ Z.k y := by
  let F := (testsAt n j (endsIn (Z.core y))).filter (Z.survives L r x)
  rcases F.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · rw [show (testsAt n j (endsIn (Z.core y))).filter (Z.survives L r x) = ∅ from h]
    simp
  obtain ⟨hclass, success⟩ := mem_filter.mp hq
  obtain ⟨_, eq, he⟩ := mem_filter.mp hclass
  have inside : q.2.2.1 ∈ Z.core y := he
  have count := L.screened_count r encounters Z.sameEnd Z.cap x q success
  rw [sameEnd, cap, eq, Z.same y _ inside, Z.sameCap y _ inside] at count
  exact count

end Zones
end
end TotalColoring.Oriented.System
