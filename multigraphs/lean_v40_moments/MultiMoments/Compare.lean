import MultiTotal.Moments
import MultiMoments.Constants

/-!
## Comparison with the constants in Lemma 2.10

At order k, the recursive budget is at most twice its last summand.
For j = k(2n+3) at least four, each of the 2n+3 route factors costs
at most j(k+1) times its corresponding parameter. The remaining factors
of the printed constant absorb the factor two, including the first
moment order when n is positive.
-/

namespace MultiTotal.Moments

open TotalColoring.Selection
noncomputable section

private theorem budget_le (k : ℕ) :
    Source.budget (fun _ => 1) k ≤ 2 * (2 * (k : ℝ) ^ 2) ^ k := by
  induction k with
  | zero => norm_num [Source.budget]
  | succ k ih =>
    rw [Source.budget, mul_one, mul_one, Nat.cast_succ]
    have grow : 2 * (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    have two : 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
      linarith only [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
    have prev : Source.budget (fun _ => 1) k ≤ (2 * ((k : ℝ) + 1) ^ 2) ^ (k + 1) := by
      rw [pow_succ, mul_comm]
      exact ih.trans (mul_le_mul two (pow_le_pow_left₀ (by positivity) grow k)
        (by positivity) (by positivity))
    linarith only [prev]

private def routeFactor (n k : ℕ) (m d : ℝ) : ℝ :=
  let j := k * (2 * n + 3)
  (j : ℝ) ^ j * ((k : ℝ) + 1) ^ j * m ^ k * d ^ (2 * k * n)

variable {n k : ℕ} {u m r d : ℝ}

private theorem route_le (hk : 1 ≤ k) (usual : n ≠ 0 ∨ k ≠ 1)
    (hu : 0 ≤ u) (hm : 1 ≤ m) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    let j := k * (2 * n + 3)
    (u * ((2 * m + j) * ((2 * (r + 1) + j) ^ 2 * (2 * (d + 1) + j) ^ (2 * n)))) ^ k ≤
      routeFactor n k m d * (u * r ^ 2) ^ k := by
  intro j
  let b := (j : ℝ) * ((k : ℝ) + 1)
  have four : 4 ≤ j := by
    rcases usual with ne | ne
    · exact Nat.mul_le_mul hk (show 4 ≤ 2 * n + 3 by omega)
    · exact Nat.mul_le_mul (show 2 ≤ k by omega) (show 2 ≤ 2 * n + 3 by omega)
  have space : (j : ℝ) + 4 ≤ b := by
    have h : j + 4 ≤ j * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      exact Nat.add_le_add_right ((Nat.mul_le_mul four hk) : 4 * 1 ≤ j * k) j
    unfold b
    exact_mod_cast h
  have line (x : ℝ) (hx : 1 ≤ x) : 2 * (x + 1) + j ≤ b * x := by
    linarith only [hx, mul_le_mul_of_nonneg_right space (zero_le_one.trans hx),
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) j)]
  have first : 2 * m + j ≤ b * m := by linarith only [line m hm]
  have bn : 0 ≤ b := by unfold b; positivity
  have pack : u * ((b * m) * ((b * r) ^ 2 * (b * d) ^ (2 * n))) =
      b ^ (2 * n + 3) * m * d ^ (2 * n) * (u * r ^ 2) := by
    rw [pow_add b, mul_pow b d]
    ring
  calc
    _ ≤ (u * ((b * m) * ((b * r) ^ 2 * (b * d) ^ (2 * n)))) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hu
      refine mul_le_mul first ?_ (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (line r hr) 2)
        (pow_le_pow_left₀ (by positivity) (line d hd) (2 * n)) (by positivity) (by positivity)
    _ = routeFactor n k m d * (u * r ^ 2) ^ k := by
      rw [pack, mul_pow, mul_pow (b ^ (2 * n + 3) * m), mul_pow (b ^ (2 * n + 3)),
        ← pow_mul, ← pow_mul d, Nat.mul_comm (2 * n + 3) k,
        show 2 * n * k = 2 * k * n by ring]
      unfold b
      rw [mul_pow]
      rfl

private theorem phi_leaves_room (hk : 1 ≤ k) (usual : n ≠ 0 ∨ k ≠ 1)
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    4 * (2 * (k : ℝ) ^ 2) ^ k * routeFactor n k m d ≤ phi n m d k := by
  have nn : 0 ≤ routeFactor n k m d := by unfold routeFactor; dsimp only; positivity
  have eq : lambdaK n m d k =
      (((n : ℝ) + 1) ^ (2 * k) * 4 ^ k) * routeFactor n k m d := by
    unfold lambdaK routeFactor
    dsimp only
    ring
  by_cases one : k = 1
  · subst k
    have large : 2 ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
    have sq := pow_le_pow_left₀ (by norm_num) large 2
    rw [phi,eq,le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right sq nn,nn]
  · have step : (2 * (k : ℝ) ^ 2) ^ k * lambdaK n m d k ≤ phi n m d k := by
      obtain ⟨i,rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      rw [phi,Nat.cast_add,Nat.cast_ofNat]
      exact le_max_right _ _
    have a : 1 ≤ ((n : ℝ) + 1) ^ (2 * k) :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have b : 4 ≤ (4 : ℝ) ^ k :=
      (show (4 : ℝ) ≤ 4 ^ 1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hk)
    have room := b.trans (le_mul_of_one_le_left (by positivity) a)
    refine le_trans ?_ step
    rw [eq,mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right room nn) (by positivity)

/-- The only order excluded from the comparison is k = 1 at influence
length zero. That case needs a direct variance estimate. -/
theorem compare (hk : 1 ≤ k) (usual : n ≠ 0 ∨ k ≠ 1)
    (hu : 0 ≤ u) (hm : 1 ≤ m) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    2 * bound n k u m r d ≤ phi n m d k * (u * r ^ 2) ^ k := by
  unfold bound
  dsimp only
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (budget_le k) (route_le hk usual hu hm hr hd)
    (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc, ← mul_assoc (2 : ℝ) 2,
    show (2 : ℝ) * 2 = 4 by norm_num, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phi_leaves_room hk usual hm hd) (by positivity)

end
end MultiTotal.Moments
