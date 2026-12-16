import MultiTotal.CovarianceLocal
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
## Claim 10.1. Histories of the path trials

A path name p carries its color and the set of its ends in V.
A private leaf is absent from this set. A coordinate contains the
trials and thinning coins for a single path in all rounds.
-/

namespace MultiTotal.Holder

open Finset Rounds
open scoped Classical
noncomputable section

variable {V Q C A : Type} (J : SimpleGraph V) (ends : Q → Finset V) (color : Q → C)

/-- Only a different attempt can discard an attempt in the same round. -/
def conflict (p q : Q) : Prop :=
  p ≠ q ∧ ((∃ x ∈ ends p, x ∈ ends q) ∨
    (color p = color q ∧ ∃ x ∈ ends p, ∃ y ∈ ends q, J.Adj x y))

theorem conflict_symm {p q : Q} (h : conflict J ends color p q) :
    conflict J ends color q p := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨x, hp, hq⟩ | ⟨eq, x, hp, y, hq, adj⟩
  · exact .inl ⟨x, hq, hp⟩
  · exact .inr ⟨eq.symm, y, hq, x, hp, adj.symm⟩

/-- The two factors of availability at an end. H records earlier selections. -/
def free (H : Q → Prop) (x : V) : Prop := ∀ p, x ∈ ends p → ¬H p

def clear (H : Q → Prop) (i : C) (x : V) : Prop :=
  ∀ p, color p = i → ∀ y ∈ ends p, y = x ∨ J.Adj y x → ¬H p

def available (H : Q → Prop) (q : Q) : Prop :=
  ∀ x ∈ ends q, free ends H x ∧ clear J ends color H (color q) x

theorem available_congr {H K : Q → Prop} (q : Q)
    (same : ∀ p, p = q ∨ conflict J ends color p q → (H p ↔ K p)) :
    available J ends color H q ↔ available J ends color K q := by
  refine forall_congr' fun x => forall_congr' fun hx => and_congr ?_ ?_
  · refine forall_congr' fun p => forall_congr' fun hp => not_congr (same p ?_)
    exact or_iff_not_imp_left.mpr fun ne => ⟨ne, .inl ⟨x, hp, hx⟩⟩
  · refine forall_congr' fun p => forall_congr' fun eq => forall_congr' fun y =>
      forall_congr' fun hy => forall_congr' fun hit => not_congr (same p ?_)
    refine or_iff_not_imp_left.mpr fun ne => ⟨ne, ?_⟩
    rcases hit with rfl | edge
    · exact .inl ⟨_, hy, hx⟩
    · exact .inr ⟨eq, y, hy, x, hx, edge⟩

variable (trial coin : Q → A → ℕ → Prop) (a : Q → A)

/-- Evaluate a single round with its previously selected paths fixed. -/
private def stage (H : Q → Prop) : Run Q where
  trial p := trial p (a p)
  coin p := coin p (a p)
  available p _ := available J ends color H p

/-- The selected set at the start of round i. A successful selection persists. -/
def held : ℕ → Q → Prop
  | 0 => fun _ => False
  | i + 1 => fun p => held i p ∨
      (stage J ends color trial coin a (held i)).selected (conflict J ends color) p i

def run : Run Q where
  trial p := trial p (a p)
  coin p := coin p (a p)
  available p i := available J ends color (held J ends color trial coin a i) p

theorem first_attempt (p : Q) :
    (run J ends color trial coin a).attempt p 0 ↔ trial p (a p) 0 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro x _
  exact ⟨fun _ _ h => h, fun _ _ _ _ _ h => h⟩

theorem held_iff (i : ℕ) (p : Q) :
    held J ends color trial coin a i p ↔
      ∃ j < i, (run J ends color trial coin a).selected (conflict J ends color) p j := by
  induction i with
  | zero => simp [held]
  | succ i ih =>
    simp only [held, ih]
    constructor
    · rintro (⟨j, hj, hjp⟩ | now)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hjp⟩
      · exact ⟨i, Nat.lt_succ_self _, now⟩
    · rintro ⟨j, hj, hjp⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact .inl ⟨j, lt, hjp⟩
      · exact .inr hjp

def opened (t : ℕ) (p : Q) (v : A) : Prop := ∃ i < t, trial p v i

def history (t : ℕ) (b : Q → A) (p : Q) : Set ℕ × Set ℕ :=
  (run J ends color trial coin b).record (conflict J ends color) t p

theorem closed (t : ℕ) (p : Q) (h : ¬opened trial t p (a p)) :
    history J ends color trial coin t a p = (∅, ∅) :=
  Run.closed _ t h

theorem pair (t : ℕ) {b : Q → A} {s : Q} (same : ∀ q, q ≠ s → a q = b q) :
    Run.Pair (conflict J ends color) s t (run J ends color trial coin a)
      (run J ends color trial coin b) := by
  constructor
  · intro p ne i _
    change (trial p (a p) i ↔ trial p (b p) i) ∧ (coin p (a p) i ↔ coin p (b p) i)
    rw [same p ne]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro q i _ choices
    apply available_congr J ends color q
    intro p near
    rw [held_iff, held_iff]
    exact exists_congr fun j => and_congr_right (choices p near j)

variable [Fintype Q]

def adj (p : Q) : Finset Q := univ.filter (conflict J ends color p)

theorem mem_adj {p q : Q} : q ∈ adj J ends color p ↔ conflict J ends color p q := by
  simp only [adj, mem_filter, mem_univ, true_and]

theorem adj_symm (p q : Q) (h : q ∈ adj J ends color p) : p ∈ adj J ends color q :=
  (mem_adj J ends color).mpr (conflict_symm J ends color ((mem_adj J ends color).mp h))

/-- Claim 10.1 in the form needed for the covariance and moment bounds. -/
theorem influence (t : ℕ) :
    Covariance.Influence (adj J ends color) (opened trial t) (2 * t)
      (history J ends color trial coin t) := by
  intro s x y same p diff
  have edges : (fun i j => j ∈ adj J ends color i) = conflict J ends color :=
    funext fun _ => funext fun _ => propext (mem_adj J ends color)
  have live : (run J ends color trial coin x).live (run J ends color trial coin y) t =
      (fun q => opened trial t q (x q) ∨ opened trial t q (y q)) := by
    funext q
    apply propext
    constructor
    · rintro ⟨i, hi, left | right⟩
      · exact .inl ⟨i, hi, left⟩
      · exact .inr ⟨i, hi, right⟩
    · rintro (⟨i, hi, left⟩ | ⟨i, hi, right⟩)
      · exact ⟨i, hi, .inl left⟩
      · exact ⟨i, hi, .inr right⟩
  rw [edges, ← live]
  exact Run.influence (pair J ends color trial coin x t same) diff

end
end MultiTotal.Holder
