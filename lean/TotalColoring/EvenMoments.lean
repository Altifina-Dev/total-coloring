import TotalColoring.PowerVariance

/-! Even moments from resampling variance moments. Constants here
depend only on the moment order and the resampling bounds. -/

namespace TotalColoring.Selection.Source
open Finset
noncomputable section

variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A]
    (D : Source P A) (f : (P → A) → ℝ)

def moment (k : ℕ) := D.law.avg (D.power f (2 * k))

theorem moment_nn (k : ℕ) : 0 ≤ D.moment f k :=
  D.law.avg_nonneg (fun _ => (even_two_mul k).pow_nonneg _)

theorem second_moment : D.moment f 1 = D.law.variance f := by
  let c := D.law.avg f
  have eq : D.power f (2 * 1) = fun x => f x ^ 2 - (2 * c) * f x + c ^ 2 := by
    funext x
    unfold power centered c
    norm_num
    ring
  rw [moment, eq, Law.avg_add, Law.avg_sub, Law.avg_const, Law.avg_mul, Law.variance]
  unfold c
  ring

theorem mean_power (k : ℕ) :
    D.law.avg (D.power f (k + 1)) ^ 2 ≤ D.moment f k * D.moment f 1 := by
  have cs := D.law.square_mean (D.power f k) (D.centered f)
  have eq : D.power f (k + 1) = fun x => D.power f k x * D.centered f x := by
    funext x
    exact pow_succ _ k
  have sq : D.power f (2 * k) = fun x => D.power f k x ^ 2 := by
    funext x
    rw [Nat.mul_comm, power, pow_mul]
    rfl
  rw [eq, moment, moment, sq]
  exact cs

theorem variance_to_moment (k : ℕ) :
    D.law.variance (D.power f (k + 1)) =
      D.moment f (k + 1) - D.law.avg (D.power f (k + 1)) ^ 2 := by
  unfold Law.variance moment power
  rw [Nat.mul_comm 2 (k + 1)]
  simp only [pow_mul]

def expense (k : ℕ) := D.law.avg (fun x => D.psi f x ^ k)

theorem moment_step (k : ℕ) :
    D.moment f (k + 1) ≤ D.moment f k * D.expense f 1 +
      (2 * ((k : ℝ) + 1) ^ 2) ^ (k + 1) * D.expense f (k + 1) := by
  let c := 2 * ((k : ℝ) + 1) ^ 2
  have point (x) : c * (D.power f (2 * k) x * D.psi f x) ≤
      D.power f (2 * (k + 1)) x + c ^ (k + 1) * D.psi f x ^ (k + 1) := by
    rw [mul_comm (D.power f (2 * k) x), ← mul_assoc, ← mul_pow]
    exact power_split (D.centered f x) _ k (mul_nonneg (by unfold c; positivity) (D.psi_nonneg f x))
  have split := D.law.avg_le point
  rw [Law.avg_mul, Law.avg_add, Law.avg_mul] at split
  change c * _ ≤ D.moment f (k + 1) + c ^ (k + 1) * D.expense f (k + 1) at split
  have var := D.power_variance f k
  rw [D.variance_to_moment] at var
  have base : 2 * D.moment f 1 ≤ D.expense f 1 := by
    simpa only [D.second_moment, expense, pow_one] using D.variance_bound f
  have prev := mul_le_mul_of_nonneg_left base (D.moment_nn f k)
  unfold c at split
  linarith only [split, var, prev, D.mean_power f k]

/-- A recursive constant with no real powers. -/
def budget (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => budget a k * a 1 + (2 * ((k : ℝ) + 1) ^ 2) ^ (k + 1) * a (k + 1)

theorem moments (a : ℕ → ℝ) (s : ℝ) (k : ℕ)
    (bound : ∀ i, 1 ≤ i → i ≤ k → D.expense f i ≤ a i * s ^ i) :
    D.moment f k ≤ budget a k * s ^ k := by
  induction k with
  | zero =>
    unfold moment power
    simp [budget, Law.avg_const]
  | succ k ih =>
    have prev := ih fun i hi hi' => bound i hi (by omega)
    have nn : 0 ≤ D.expense f 1 := D.law.avg_nonneg fun x => pow_nonneg (D.psi_nonneg f x) _
    refine (D.moment_step f k).trans ?_
    have one := bound 1 le_rfl (by omega)
    rw [pow_one] at one
    have lower := mul_le_mul prev one nn ((D.moment_nn f k).trans prev)
    have upper := mul_le_mul_of_nonneg_left (bound (k + 1) (by omega) le_rfl)
      (by positivity : 0 ≤ (2 * ((k : ℝ) + 1) ^ 2) ^ (k + 1))
    refine (add_le_add lower upper).trans_eq ?_
    rw [budget, pow_succ s]
    ring

end
end TotalColoring.Selection.Source
