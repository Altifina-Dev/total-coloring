import TotalColoring.SelectionLaw
import TotalColoring.SelectionMoment

/-!
# Conditioning on one successful trial

At fixed history, conditioning on a positive-probability trial clamps
its rate to one. The other coordinates retain their original rates. This
gives the mean and product identity used by `Law.round_moment` for the
actual Bernoulli trial space. We never include the clamped coordinate
in that moment.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P]
variable (r : P → ℝ) (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1)

/-- Factorization of a product of coordinate functions on any subfamily. -/
theorem bernoulli_avg_product (s : Finset P) (F : P → Bool → ℝ) :
    (bernoulli r hr).avg (fun x => ∏ i ∈ s, F i (x i)) =
      ∏ i ∈ s, ∑ b : Bool, bitMass (r i) b * F i b := by
  let G (i : P) (b : Bool) := bitMass (r i) b * (if i ∈ s then F i b else 1)
  calc
    _ = ∑ x : P → Bool, ∏ i, G i (x i) := by
      unfold Law.avg bernoulli
      dsimp only
      apply sum_congr rfl
      intro x _
      unfold G
      rw [prod_mul_distrib, prod_ite_mem, univ_inter]
    _ = ∏ i, ∑ b, G i b := (Fintype.prod_sum (κ := fun _ => Bool) G).symm
    _ = ∏ i, (if i ∈ s then ∑ b : Bool, bitMass (r i) b * F i b else 1) := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [G, hi]
      · simp [G, hi, bitMass]
    _ = _ := by rw [prod_ite_mem, univ_inter]

theorem bernoulli_avg_coordinate (p : P) (f : Bool → ℝ) :
    (bernoulli r hr).avg (fun x => f (x p)) = ∑ b, bitMass (r p) b * f b := by
  simpa only [prod_singleton] using bernoulli_avg_product r hr {p} (fun _ => f)

/-- Rates of the conditional experiment. -/
def clampRate (forced : Option P) (i : P) : ℝ := if some i = forced then 1 else r i

omit [Fintype P] in
include hr in
theorem clamp_unit (forced : Option P) (i : P) :
    0 ≤ clampRate r forced i ∧ clampRate r forced i ≤ 1 := by
  unfold clampRate
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hr i

def clamped (forced : Option P) : Law (P → Bool) :=
  bernoulli (clampRate r forced) (clamp_unit r hr forced)

/-- On every outcome the original mass restricted to success is the
success rate times the clamped mass. This identity also holds at rate
zero, where it has no conditional-probability interpretation. -/
theorem clamped_mass (p : P) (x : P → Bool) :
    (if x p = true then (bernoulli r hr).mass x else 0) =
      r p * (clamped r hr (some p)).mass x := by
  unfold clamped bernoulli
  dsimp only
  have he : ∏ i ∈ univ.erase p, bitMass (clampRate r (some p) i) (x i) =
      ∏ i ∈ univ.erase p, bitMass (r i) (x i) := by
    apply prod_congr rfl
    intro i hi
    simp [clampRate, (mem_erase.mp hi).1]
  rw [← mul_prod_erase univ (fun i => bitMass (r i) (x i)) (mem_univ p),
    ← mul_prod_erase univ (fun i => bitMass (clampRate r (some p) i) (x i)) (mem_univ p), he]
  cases x p <;> simp [clampRate, bitMass]

/-- The clamped law is exactly the conditional law for a positive rate. -/
theorem clamped_conditional (p : P) (hp : 0 < r p) (E : (P → Bool) → Prop) :
    (clamped r hr (some p)).prob E =
      (bernoulli r hr).prob (fun x => x p = true ∧ E x) / r p := by
  classical
  apply (eq_div_iff hp.ne').mpr
  rw [mul_comm]
  unfold Law.prob
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : E x
  · simpa [h] using (clamped_mass r hr p x).symm
  · simp [h]

/-- A contribution fixed by the history is paid precisely on success. -/
def payout (value : P → ℝ) (p : P) (x : P → Bool) : ℝ :=
  if x p then value p else 0

theorem payout_mean (s : Finset P) (forced : Option P) (value : P → ℝ) :
    ∑ p ∈ remaining s forced, (clamped r hr forced).avg (payout value p) =
      ∑ p ∈ remaining s forced, r p * value p := by
  apply sum_congr rfl
  intro p hp
  have hne : some p ≠ forced := by
    intro he
    subst forced
    exact omitted s p hp
  have hb : (univ : Finset Bool) = {true, false} := by ext b; cases b <;> simp
  unfold clamped payout
  rw [bernoulli_avg_coordinate _ _ p (fun b => if b then value p else 0),
    hb, sum_insert (by simp), sum_singleton]
  simp [bitMass, clampRate, hne]

/-- The factorization for the other trials follows directly from the
coordinate product formula. -/
theorem payout_product (s : Finset P) (forced : Option P) (value : P → ℝ) (h w : ℝ) :
    (clamped r hr forced).avg (fun x =>
      Real.exp (h * (∑ p ∈ remaining s forced, payout value p x) / (2 * w))) =
      ∏ p ∈ remaining s forced, (clamped r hr forced).avg
        (fun x => Real.exp (h * payout value p x / (2 * w))) := by
  let F (i : P) (b : Bool) := Real.exp (h * (if b then value i else 0) / (2 * w))
  calc
    _ = (clamped r hr forced).avg (fun x => ∏ i ∈ remaining s forced, F i (x i)) := by
      apply congrArg (clamped r hr forced).avg
      funext x
      simp only [div_eq_mul_inv, mul_sum, sum_mul, Real.exp_sum, F, payout]
    _ = ∏ i ∈ remaining s forced, ∑ b, bitMass (clampRate r forced i) b * F i b :=
      bernoulli_avg_product _ (clamp_unit r hr forced) _ F
    _ = _ := by
      apply prod_congr rfl
      intro i _
      exact (bernoulli_avg_coordinate _ (clamp_unit r hr forced) i (F i)).symm

/-- At fixed history this proves the conditional moment bound using
only the individual rates and the bounds on the endpoint contributions. -/
theorem payout_moment (s : Finset P) (forced : Option P) (value : P → ℝ)
    {h w M : ℝ} (hh : 0 ≤ h) (hw : 0 < w)
    (bounds : ∀ p ∈ remaining s forced, 0 ≤ value p ∧ value p ≤ 2 * w)
    (budget : ∑ p ∈ remaining s forced, r p * value p ≤ M) :
    (clamped r hr forced).avg (fun x =>
      Real.exp (h * (∑ p ∈ remaining s forced, payout value p x) / (2 * w))) ≤
      Real.exp ((Real.exp h - 1) / (2 * w) * M) := by
  refine (clamped r hr forced).round_moment s forced (payout value) hh hw ?_
    (payout_product r hr s forced value h w) ?_
  · intro p hp x _
    unfold payout
    split
    · exact bounds p hp
    · exact ⟨le_rfl, by positivity⟩
  · rw [payout_mean]
    exact budget

end

end TotalColoring.Selection
