import TotalColoring.ContactTower
import TotalColoring.ContactFresh
import TotalColoring.Resample

/-! Conditional exponential moments for the complete finite record law.
Values may depend on all prior trials and coins. The accumulated payout
is evaluated on the same record as the adaptive selection. -/

namespace TotalColoring.Selection.BitTable

open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {R : ℕ} (B : BitTable P R)
    (U : Fin R → Finset P) (value : Fin R → Run P R → P → ℝ)

def adapted : Prop :=
  ∀ i : Fin R, ∀ n : ℕ, i.val ≤ n → ∀ x y, value i (splice n n x y) = value i x

def paid (i : Fin R) (x : Run P R) :=
  ∑ p ∈ U i, payout (value i x) p (fun q => (x q).1 i)

def total (n : ℕ) (x : Run P R) := ∑ i ∈ earlier R n, paid U value i x

theorem earlier_step (i : Fin R) :
    earlier R (i.val + 1) = insert i (earlier R i.val) := by
  ext j
  simp only [earlier, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

omit [Fintype P] [DecidableEq P] in
theorem total_step (i : Fin R) (x : Run P R) :
    total U value (i.val + 1) x = total U value i.val x + paid U value i x := by
  rw [total, earlier_step, sum_insert (by simp [earlier]), add_comm]
  rfl

omit [Fintype P] [DecidableEq P] in
theorem total_past (ready : adapted value) (n : ℕ) (x y : Run P R) :
    total U value n (splice n n x y) = total U value n x := by
  refine sum_congr rfl fun i hi => ?_
  have h := (mem_filter.mp hi).2
  unfold paid
  rw [ready i n (le_of_lt h) x y]
  simp [splice, front, h]

theorem fresh_bound (ready : adapted value) (i : Fin R) (x : Run P R)
    {h w M : ℝ} (hh : 0 ≤ h) (hw : 0 < w)
    (bounds : ∀ p ∈ U i, 0 ≤ value i x p ∧ value i x p ≤ 2 * w)
    (budget : ∑ p ∈ U i, B.rate p i * value i x p ≤ M) :
    B.source.law.avg (fun y =>
      Real.exp (h * paid U value i (splice i.val i.val x y) / (2 * w))) ≤
        Real.exp ((Real.exp h - 1) / (2 * w) * M) := by
  let f (z : P → Bool) := Real.exp (h * (∑ p ∈ U i, payout (value i x) p z) / (2 * w))
  have eq (y : Run P R) : paid U value i (splice i.val i.val x y) =
      ∑ p ∈ U i, payout (value i x) p (fun q => (y q).1 i) := by
    unfold paid
    rw [ready i _ le_rfl]
    simp [splice, front]
  simp only [eq]
  refine (B.trial_avg i f).trans_le ?_
  have same : remaining (U i) none = U i := by simp [remaining]
  have cost := payout_moment (fun p => B.rate p i) (fun p => B.hrate p i)
    (U i) none (value i x) (M := M) hh hw (by rwa [same]) (by rwa [same])
  rw [same] at cost
  have rates : clampRate (fun p => B.rate p i) none = (fun p => B.rate p i) := by
    funext p
    simp [clampRate]
  simpa only [clamped, rates] using cost

theorem total_moment (ready : adapted value) (M : Fin R → ℝ)
    {h w : ℝ} (hh : 0 ≤ h) (hw : 0 < w)
    (bounds : ∀ i x, ∀ p ∈ U i, 0 ≤ value i x p ∧ value i x p ≤ 2 * w)
    (budget : ∀ i x, ∑ p ∈ U i, B.rate p i * value i x p ≤ M i) :
    B.source.law.avg (fun x => Real.exp (h * total U value R x / (2 * w))) ≤
      Real.exp ((Real.exp h - 1) / (2 * w) * ∑ i, M i) := by
  let c := (Real.exp h - 1) / (2 * w)
  let f (n : ℕ) (x : Run P R) := Real.exp (h * total U value n x / (2 * w))
  let μ := B.source.law
  have step (i : Fin R) : μ.avg (f (i.val + 1)) ≤ Real.exp (c * M i) * μ.avg (f i.val) := by
    refine (B.splice_avg i.val _).trans_le ?_
    rw [← Law.avg_mul]
    apply μ.avg_le
    intro x
    have eq (y : Run P R) : f (i.val + 1) (splice i.val i.val x y) =
        f i.val x * Real.exp (h * paid U value i (splice i.val i.val x y) / (2 * w)) := by
      unfold f
      rw [total_step, total_past U value ready, mul_add, add_div, Real.exp_add]
    simp only [eq]
    rw [Law.avg_mul, mul_comm (Real.exp (c * M i))]
    exact mul_le_mul_of_nonneg_left (B.fresh_bound U value ready i x hh hw (bounds i x)
      (budget i x)) (Real.exp_pos _).le
  suffices ∀ n ≤ R, μ.avg (f n) ≤ Real.exp (c * ∑ i ∈ earlier R n, M i) by
    simpa only [earlier_all] using this R le_rfl
  intro n hn
  induction n with
  | zero => simp [f, total, earlier, Law.avg_const]
  | succ n ih =>
    let i : Fin R := ⟨n, hn⟩
    rw [show earlier R (n + 1) = insert i (earlier R n) from earlier_step i,
      sum_insert (show i ∉ earlier R n by simp [earlier, i]), mul_add, Real.exp_add]
    exact (step i).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le)

end
end TotalColoring.Selection.BitTable
