import TotalColoring.ContactTally
import TotalColoring.ContactLoss

/-! A counted attempt is a successful trial on an available path
when the conditional first moment is within budget. The specified
trial contributes at most one path weight across all rounds. -/

namespace TotalColoring.Selection.Tests

open Finset BitTable
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {R : ℕ} (T : Tests P)
    (B : BitTable P R) (a : P → ℝ) (p : P) (i : Fin R) (M : Fin R → ℝ)

def eligible (j : Fin R) (x : Run P R) (q : P) : Prop :=
  (T.schedule R R).available j.val q ((T.schedule R R).selected j.val x)

def cost (j : Fin R) (x : Run P R) :=
  ∑ q, B.rate q j * (if T.eligible j x q then a q else 0)

def credit (j : Fin R) (x : Run P R) (q : P) :=
  if T.cost B a j x ≤ M j ∧ T.eligible j x q ∧ ¬(q = p ∧ j = i) then a q else 0

def counted := total (fun _ => univ) (T.credit B a p i M) R

omit [Fintype P] in
theorem eligible_past (j : Fin R) (n : ℕ) (hj : j.val ≤ n) (x y : Run P R) (q : P) :
    T.eligible j (splice n n x y) q ↔ T.eligible j x q := by
  unfold eligible
  rw [T.splice_selected x y hj hj]

theorem credit_past : adapted (T.credit B a p i M) := by
  intro j n hj x y
  funext q
  have eq : T.cost B a j (splice n n x y) = T.cost B a j x := by
    apply sum_congr rfl
    intro r _
    by_cases h : T.eligible j x r <;> simp [T.eligible_past j n hj, h]
  unfold credit
  split <;> split
  · rfl
  · rename_i h g
    exact (g ⟨eq ▸ h.1, (T.eligible_past j n hj x y q).mp h.2.1, h.2.2⟩).elim
  · rename_i h g
    exact (h ⟨eq.symm ▸ g.1, (T.eligible_past j n hj x y q).mpr g.2.1, g.2.2⟩).elim
  · rfl

theorem credit_bounds {w : ℝ} (hw : 0 < w) (bounds : ∀ q, 0 ≤ a q ∧ a q ≤ 2 * w)
    (j : Fin R) (x : Run P R) (q : P) : 0 ≤ T.credit B a p i M j x q ∧
      T.credit B a p i M j x q ≤ 2 * w := by
  unfold credit
  split
  · exact bounds q
  · exact ⟨le_rfl, by positivity⟩

theorem credit_budget (nn : ∀ q, 0 ≤ a q) (mn : ∀ j, 0 ≤ M j)
    (j : Fin R) (x : Run P R) :
    ∑ q, (B.force p i).rate q j * T.credit B a p i M j x q ≤ M j := by
  by_cases counted : T.cost B a j x ≤ M j
  · refine le_trans ?_ counted
    unfold cost
    refine sum_le_sum fun q _ => ?_
    by_cases valid : T.eligible j x q
    · by_cases hit : q = p ∧ j = i
      · unfold credit
        rw [ite_eq_right (fun k => k.2.2 hit), mul_zero, ite_eq_left valid]
        exact mul_nonneg (B.hrate q j).1 (nn q)
      · have eq : (B.force p i).rate q j = B.rate q j := by
          by_cases h : q = p
          · simp [force, clampRate, h, show j ≠ i from fun e => hit ⟨h, e⟩]
          · simp [force, h]
        simp [eq, credit, counted, valid, hit]
    · simp [credit, valid]
  · simpa [credit, counted] using mn j

theorem counted_cover {w : ℝ} (hw : 0 < w) (bounds : ∀ q, 0 ≤ a q ∧ a q ≤ 2 * w)
    (x : Run P R) (ok : ∀ j, T.cost B a j x ≤ M j) :
    (∑ q, if (T.schedule R R).selected R x q then a q else 0) ≤
      T.counted B a p i M x + 2 * w := by
  let f (q : P) (j : Fin R) := payout (T.credit B a p i M j x) q (fun r => (x r).1 j)
  have nn (q j) : 0 ≤ f q j := by
    unfold f payout
    split
    · exact (T.credit_bounds B a p i M hw bounds j x q).1
    · exact le_rfl
  have point (q) : (if (T.schedule R R).selected R x q then a q else 0) ≤
      (∑ j, f q j) + if q = p then 2 * w else 0 := by
    have sn := sum_nonneg (s := univ) (fun j _ => nn q j)
    by_cases h : q = p
    · rw [ite_eq_left h]
      refine le_trans ?_ (le_add_of_nonneg_left sn)
      split
      · exact (bounds q).2
      · exact by positivity
    rw [ite_eq_right h, add_zero]
    split
    · rename_i selected
      obtain ⟨j, _, acc⟩ := (T.selected_iff le_rfl q x).mp selected
      have valid : T.eligible j x q := acc.1.1.2
      have bit := (T.trial_at j q x).mp acc.1.1.1
      refine le_trans ?_ (single_le_sum (f := f q) (fun j _ => nn q j) (mem_univ j))
      simp [f, payout, bit, credit, valid, ok j, h]
    · exact sn
  refine (sum_le_sum (fun q _ => point q)).trans_eq ?_
  rw [sum_add_distrib, sum_comm]
  simp [counted, total, earlier_all, paid, f]

end
end TotalColoring.Selection.Tests
