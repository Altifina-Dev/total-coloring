import MultiGroup.Slack
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-! Odd columns are colors available at an odd number of vertices.
The late palette can be embedded into any set of all colors. -/

namespace MultiTotal.Ordinary

open Finset
open scoped Classical
noncomputable section

variable {C L : Type} [Fintype C] [Fintype L]

def columns (m : ℕ) (h : C → ℕ) := univ.filter fun i => Odd (m - h i)

def oddCount (a : L → ℕ) := (univ.filter fun i => Odd (a i)).card

theorem oddCount_one (z : L → ℕ) (one : ∀ i, z i ≤ 1) :
    oddCount z = ∑ i, z i := by
  rw [oddCount,card_filter]
  refine sum_congr rfl fun i _ => ?_
  have := one i
  split <;> simp only [Nat.odd_iff] at * <;> omega

/-- Each missed representative can change the count for just its own color. -/
theorem odd_change (a z : L → ℕ) (one : ∀ i, z i ≤ 1) :
    (∑ i, z i) ≤ oddCount (fun i => a i + z i) + ∑ i, a i ∧
    oddCount (fun i => a i + z i) ≤ (∑ i, z i) + ∑ i, a i := by
  rw [oddCount,card_filter,← sum_add_distrib,← sum_add_distrib]
  constructor <;> refine sum_le_sum fun i _ => ?_
  · have := one i
    split <;> simp only [Nat.odd_iff] at * <;> omega
  · split <;> simp only [Nat.odd_iff] at * <;> omega

theorem odd_room (a z : L → ℕ) {b d τ : ℕ} {θ : ℝ}
    (slack : MultiTotal.Group.Slack (Fintype.card L) b θ d τ)
    (one : ∀ i, z i ≤ 1) (center : (∑ i, z i) + d = Fintype.card L)
    (miss : (∑ i, a i) ≤ τ) :
    3*θ*Fintype.card L ≤ (oddCount (fun i => a i + z i) : ℝ) ∧
    (oddCount (fun i => a i + z i) : ℝ) ≤ (1-θ)*Fintype.card L := by
  obtain ⟨le,ge⟩ := odd_change a z one
  have lo : (Fintype.card L : ℝ) ≤ oddCount (fun i => a i + z i) + (d : ℝ) + τ := by
    exact_mod_cast (show Fintype.card L ≤ oddCount (fun i => a i + z i) + d + τ by omega)
  have hi : (oddCount (fun i => a i + z i) : ℝ) + d ≤ Fintype.card L + (τ : ℝ) := by
    exact_mod_cast (show oddCount (fun i => a i + z i) + d ≤ Fintype.card L + τ by omega)
  constructor
  · linarith only [lo,slack.gaps.2]
  · linarith only [hi,slack.gaps.1]

private theorem transfer (e : L ↪ C) {P : C → Prop} {Q : L → Prop}
    [DecidablePred P] [DecidablePred Q]
    (eq : ∀ i, Q i ↔ P (e i)) :
    min (univ.filter Q).card (Fintype.card L - (univ.filter Q).card) ≤
      min (univ.filter P).card (Fintype.card C - (univ.filter P).card) := by
  have sub {p : C → Prop} {q : L → Prop} [DecidablePred p] [DecidablePred q]
      (impl : ∀ i, q i → p (e i)) :
      (univ.filter q).card ≤ (univ.filter p).card := by
    rw [← card_map (f := e)]
    refine card_le_card fun _ h => ?_
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,impl i (mem_filter.mp hi).2⟩
  have left := sub (p := P) (q := Q) fun i => (eq i).mp
  have right := sub (p := fun j => ¬ P j) (q := fun i => ¬ Q i)
    fun i => mt (eq i).mpr
  have cp := card_filter_add_card_filter_not (s := univ) P
  have cq := card_filter_add_card_filter_not (s := univ) Q
  rw [card_univ] at cp cq
  exact min_le_min left (by omega)

/-- The extra incidences occur in pairs, so the two late classes
are carried either to the corresponding classes or to their opposites. -/
theorem parity (m : ℕ) (h : C → ℕ) (e : L ↪ C) (a : L → ℕ) {k : ℕ}
    (cap : ∀ i, h (e i) ≤ m) (pair : ∀ i, ∃ t, h (e i) + a i + 2*t = k) :
    min (oddCount a) (Fintype.card L - oddCount a) ≤
      min (columns m h).card (Fintype.card C - (columns m h).card) := by
  unfold oddCount columns
  by_cases same : m % 2 = k % 2
  · refine transfer e (P := fun i => Odd (m - h i)) (Q := fun i => Odd (a i)) ?_
    intro i
    obtain ⟨t,eq⟩ := pair i
    have := cap i
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  have sw : ∀ i, (¬ Odd (a i)) ↔ Odd (m - h (e i)) := by
    intro i
    obtain ⟨t,eq⟩ := pair i
    have := cap i
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  have le := transfer e (P := fun i => Odd (m - h i)) (Q := fun i => ¬ Odd (a i)) sw
  have size := card_filter_add_card_filter_not (s := univ) (fun i => Odd (a i))
  rw [card_univ] at size
  refine le_trans ?_ le
  rw [min_comm]
  exact min_le_min (by omega) (by omega)

end
end MultiTotal.Ordinary
