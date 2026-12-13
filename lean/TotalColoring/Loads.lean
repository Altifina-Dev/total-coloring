import TotalColoring.Deletion

/-! Section 7. Transition loads after restricting to the original accepted
pairs. Deleting steps does not change the original acceptance predicate. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M A D E : Matrix V V ℝ} {ρ : V → ℝ}

/-- Weight on the simple walks using at least one removed transition.
The original terminal eligibility test is kept fixed. -/
noncomputable def deleted (M A D E : Matrix V V ℝ) (ρ : V → ℝ) (n : ℕ)
    (eligible : V → V → Prop) (x : V) : ℝ := by
  classical
  exact ∑ y, if eligible x y then
    (simpleKept M A n ∅ x y - simpleKept D E n ∅ x y) * ρ y else 0

def Dominates (P Q : Family V) : Prop :=
  ∀ B x y, 0 ≤ Q B x y ∧ Q B x y ≤ P B x y

namespace Deletion

variable (h : Deletion M A D E ρ)

include h

theorem avoid_bounds (B : Finset V) (x y : V) :
    0 ≤ avoid D B x y ∧ avoid D B x y ≤ avoid M B x y := by
  unfold avoid
  split
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨h.hd x y, h.dm x y⟩

theorem front_mono {P Q : Family V} (le : Dominates P Q) :
    Dominates (front M A P) (front D E Q) := by
  intro B x y
  simp only [front, Matrix.of_apply]
  constructor
  · exact sum_nonneg fun z _ => sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (h.avoid_bounds B x z).1 (h.he z w)) (le _ w y).1
  · apply sum_le_sum
    intro z _
    apply sum_le_sum
    intro w _
    have r := h.avoid_bounds B x z
    exact mul_le_mul (mul_le_mul r.2 (h.ea z w) (h.he z w) (r.1.trans r.2))
      (le _ w y).2 (le _ w y).1 (mul_nonneg (r.1.trans r.2) (h.ha.nn z w))

theorem clean_mono (n : ℕ) : Dominates (clean M A n) (clean D E n) := by
  induction n with
  | zero => intro B x y; simp [clean]
  | succ n ih =>
    intro B x y
    simp only [clean, Pi.add_apply, Matrix.add_apply]
    have cmp := h.front_mono ih B x y
    have fst := h.avoid_bounds B x y
    exact ⟨add_nonneg fst.1 cmp.1, add_le_add fst.2 cmp.2⟩

theorem simple_mono (n : ℕ) : Dominates (simpleKept M A n) (simpleKept D E n) :=
  h.front_mono (h.front_mono (h.clean_mono n))

theorem deleted_le (n : ℕ) (eligible : V → V → Prop) (x : V) :
    deleted M A D E ρ n eligible x ≤ cost M A D E (n + 1) x := by
  classical
  have two : (clean D E 2 ∅ *ᵥ ρ) x ≤ (clean M A 2 ∅ *ᵥ ρ) x :=
    sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (h.clean_mono 2 ∅ x y).2 (h.law.stop_nonneg y)
  have both := h.clean_cost (n + 1) ∅ x
  rw [clean_split M A n, clean_split D E n, Pi.add_apply, Pi.add_apply, add_mulVec, add_mulVec,
    Pi.add_apply, Pi.add_apply] at both
  refine le_trans (b := (simpleKept M A n ∅ *ᵥ ρ) x - (simpleKept D E n ∅ *ᵥ ρ) x)
    ?_ (by linarith only [two, both])
  unfold deleted
  simp only [mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul]
  apply sum_le_sum
  intro y _
  split
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr (h.simple_mono n ∅ x y).2) (h.law.stop_nonneg y)

theorem load (n : ℕ) (eligible : V → V → Prop) (S : Finset V) :
    ∑ x ∈ S, deleted M A D E ρ n eligible x ≤
      ((n : ℝ) + 2) * (∑ x, removed M D x) + (n + 1 : ℝ) * (∑ z, removed A E z) := by
  refine (sum_le_sum (fun x _ => h.deleted_le n eligible x)).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => h.positive (n + 1) x)).trans ?_)
  simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using h.cost_sum (n + 1)

end Deletion

/-- Deleting all matching steps touching v counts every path that uses v. -/
theorem vertex_load {ρ : V → ℝ} (law : Law M A ρ) (hm : Kernel M) (ha : Kernel A)
    (n : ℕ) (eligible : V → V → Prop) (S : Finset V) (v : V) :
    ∑ x ∈ S, deleted M A (base M {v}) A ρ n eligible x ≤ 2 * (n : ℝ) + 4 := by
  have del : Deletion M A (base M {v}) A ρ :=
    ⟨law, hm, ha, avoid_nonneg hm {v}, ha.nn, avoid_le hm {v}, fun _ _ => le_rfl⟩
  have cap : ∑ x, removed M (base M {v}) x ≤ 2 := by
    have r := risk_total hm {v}
    rw [card_singleton, Nat.cast_one, mul_one] at r
    exact r
  have zero : ∑ z, removed A A z = 0 := by simp [removed]
  refine (del.load n eligible S).trans ?_
  rw [zero, mul_zero, add_zero]
  linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ (n : ℝ) + 2 by positivity)]

/-- The two directions of one edge have combined jump weight at most 2p. -/
theorem edge_load {p : ℝ} (del : Deletion M A M E ρ)
    (n : ℕ) (eligible : V → V → Prop) (S : Finset V)
    (cap : ∑ z, removed A E z ≤ 2 * p) :
    ∑ x ∈ S, deleted M A M E ρ n eligible x ≤ 2 * ((n : ℝ) + 1) * p := by
  refine (del.load n eligible S).trans ?_
  have zero : ∑ x, removed M M x = 0 := by simp [removed]
  rw [zero, mul_zero, zero_add]
  linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ (n : ℝ) + 1 by positivity)]

theorem forbidden_loss {p d : ℝ} (del : Deletion M A M E ρ)
    (n : ℕ) (eligible : V → V → Prop) (x : V)
    (hp : 0 ≤ p) (hd : 0 ≤ d) (cap : ∀ z, removed A E z ≤ d * p) :
    deleted M A M E ρ n eligible x ≤ ((n : ℝ) + 1) * d * p := by
  refine (del.deleted_le n eligible x).trans ?_
  have zero (u : V) : removed M M u ≤ 0 := by simp [removed]
  simpa only [Nat.cast_succ, mul_zero, zero_add, mul_assoc] using
    del.cost_max le_rfl (mul_nonneg hd hp) zero cap (n + 1) x

end TotalColoring.StoppedWalk
