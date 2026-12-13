import TotalColoring.SlotsMatchingExchange

/-!
# Weighted counting for a simultaneous matching

Each target set assigns a weight to every pair it contains. The charge
of a pair is the sum of those weights. Count the charge lost through
endpoint conflicts by summing first over the old matching.
-/

namespace TotalColoring.PairPacking

open Finset
open scoped Classical
noncomputable section

variable {V I : Type*} [DecidableEq V] [Fintype I]
    (F : I → Finset (V × V)) (w : I → ℝ)

def charge (p : V × V) := ∑ i, if p ∈ F i then w i else 0

def cost (D : Finset (V × V)) := ∑ p ∈ D, charge F w p

theorem cost_eq (D : Finset (V × V)) :
    cost F w D = ∑ i, w i * ((D ∩ F i).card : ℝ) := by
  unfold cost charge
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm]

theorem charge_nonneg (pos : ∀ i, 0 ≤ w i) (p : V × V) : 0 ≤ charge F w p :=
  sum_nonneg fun i _ => by split <;> simp [pos]

theorem cost_nonneg (pos : ∀ i, 0 ≤ w i) (D : Finset (V × V)) : 0 ≤ cost F w D :=
  sum_nonneg fun p _ => charge_nonneg F w pos p

theorem cost_union (pos : ∀ i, 0 ≤ w i) (D B : Finset (V × V)) :
    cost F w (D ∪ B) ≤ cost F w D + cost F w B := by
  exact (le_add_of_nonneg_right (cost_nonneg F w pos (D ∩ B))).trans_eq
    sum_union_inter

theorem cost_blocked [Fintype V] (pos : ∀ i, 0 ≤ w i) (E M : Finset (V × V)) :
    ∑ e ∈ E, cost F w (blocked M e) ≤ 4 * (Fintype.card V : ℝ) * cost F w M := by
  unfold cost blocked
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro p _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast conflicts E p) (charge_nonneg F w pos p)

theorem cheap (pos : ∀ i, 0 ≤ w i) {s : ℕ} (hs : 0 < s) {M : Finset (V × V)}
    (small : M.card ≤ s) :
    ∃ B ⊆ M, B.card ≤ 1 ∧ M.card + 1 ≤ s + B.card ∧ s * cost F w B ≤ cost F w M := by
  rcases small.eq_or_lt with full | slack
  · obtain ⟨p, hp, best⟩ := M.exists_min_image (charge F w) (card_pos.mp (full.trans_gt hs))
    refine ⟨{p}, singleton_subset_iff.mpr hp, le_of_eq (card_singleton _),
      by rw [card_singleton, full], ?_⟩
    have := sum_le_sum (s := M) best
    simpa only [cost, sum_singleton, sum_const, nsmul_eq_mul, full] using this
  · exact ⟨∅, empty_subset _, by simp, by simp; omega,
      by simpa [cost] using cost_nonneg F w pos M⟩

/-- Discount the weight of a set by ten percent after each hit. The
cost of one, two or three lost hits is at most fifteen percent per hit. -/
theorem penalty {n n' l g : ℕ} (eq : n' + l = n + g) (loss : l ≤ 3) (gain : g ≤ 1) :
    20 * (9/10 : ℝ)^n' + 2 * (9/10 : ℝ)^n * g ≤
      20 * (9/10 : ℝ)^n + 3 * (9/10 : ℝ)^n * l := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (9/10 : ℝ)^l by positivity)
  rw [add_mul, mul_assoc 20, ← pow_add, eq, pow_add]
  have h : (0 : ℝ) ≤ (9/10 : ℝ)^n := by positivity
  obtain rfl|rfl|rfl|rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals
    obtain rfl|rfl : g = 0 ∨ g = 1 := by omega
    all_goals norm_num <;> linarith only [h]

def weight (M : Finset (V × V)) (i : I) := (9/10 : ℝ)^((M ∩ F i).card)

omit [Fintype I] in
theorem weight_pos (M : Finset (V × V)) (i : I) : 0 < weight F M i := by
  unfold weight
  positivity

theorem gain_le_cost {M D : Finset (V × V)} {e : V × V} (sub : D ⊆ M)
    (three : D.card ≤ 3) (new : e ∉ M \ D)
    (opt : ∑ i, weight F M i ≤ ∑ i, weight F (insert e (M \ D)) i) :
    2 * charge F (weight F M) e ≤ 3 * cost F (weight F M) D := by
  have each (i : I) :
      20 * weight F (insert e (M \ D)) i + 2 * (if e ∈ F i then weight F M i else 0) ≤
        20 * weight F M i + 3 * (weight F M i * ((D ∩ F i).card : ℝ)) := by
    have h := penalty (exchange_count sub new (F i))
      ((card_le_card inter_subset_left).trans three) (by split <;> decide)
    by_cases g : e ∈ F i <;> simpa [weight, g, mul_assoc] using h
  have joint := sum_le_sum (s := univ) (fun i _ => each i)
  simp only [sum_add_distrib, ← mul_sum] at joint
  rw [cost_eq]
  unfold charge
  linarith only [joint, opt]

end

end TotalColoring.PairPacking
