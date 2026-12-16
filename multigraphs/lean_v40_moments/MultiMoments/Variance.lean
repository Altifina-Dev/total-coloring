import MultiTotal.Moments

/-! At influence length zero, the second moment in Lemma 2.10 can be
estimated directly by the Efron–Stein inequality. Each walk consists
of the two output steps. -/

namespace MultiTotal.Moments

open Finset TotalColoring.Selection RouteCount Covariance
open scoped Classical
noncomputable section

variable {Q A H Y : Type} [Fintype Q] [DecidableEq Q] [Fintype A]

theorem variance_zero (D : Source Q A) (S : Schedule Q A) {h : (Q → A) → Q → H}
    {y : (Q → A) → Q → Y} {f : (Q → A) → ℝ} {w p : Q → ℝ}
    {rel : Q → Finset Q} {u m r d : ℝ}
    (influence : Influence S.adj S.opened 0 h)
    (locality : ∀ x x' q, (∀ t ∈ insert q (rel q), h x t = h x' t) → y x q = y x' q)
    (closed : ∀ x x' q, ¬S.opened q (x q) → ¬S.opened q (x' q) → y x q = y x' q)
    (sensitive : Sensitive y f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, D.openRate S q ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hm : 1 ≤ m) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (sym : ∀ q t, t ∈ rel q → q ∈ rel t)
    (outputs : ∀ q, ∑ t ∈ rel q, p t ≤ r)
    (conflicts : ∀ q, ∑ t ∈ S.adj q, p t ≤ d) :
    D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * 1)) ≤ 216 * m * (u * r ^ 2) := by
  let mask : Row Q := fun q => insert q (rel q)
  let row : Row Q := fun q => insert q (S.adj q)
  have rev (q t) : t ∈ mask q ↔ q ∈ mask t := by
    simp only [mask, mem_insert]
    exact or_congr eq_comm ⟨sym q t, sym t q⟩
  have first (q) : ∑ t ∈ mask q, D.pairRate S t ≤ 2 * (r + 1) :=
    row_bound D S hp _ q (outputs q)
  have middle (q) : ∑ t ∈ row q, D.pairRate S t ≤ 2 * (d + 1) :=
    row_bound D S hp _ q (conflicts q)
  have pay : Pays D S 3 [mask, mask] ((2 * (r + 1) + 3) ^ 2) := by
    simpa using two_masks D S 3 0 mask row mask
      (by linarith only [hr]) (by linarith only [hd]) first middle first
  have root : ∑ q, w q * D.pairRate S q ≤ 2 * m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left roots (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    have hq := (D.pair_bounds S q).2.trans
      (mul_le_mul_of_nonneg_left (hp q) (by norm_num : (0 : ℝ) ≤ 2))
    exact (mul_le_mul_of_nonneg_left hq (hw q).1).trans_eq (by ring)
  have est (z : Copies Q A) :
      ∑ i, Source.change f i z ^ 2 ≤ u * starts (S.either z) [mask, mask] w :=
    influence_sq S.adj mask mask (S.either z) 0 w (fun i => Source.change f i z)
      S.symm rev (fun q => (hw q).1) (fun q => (hw q).2)
      (fun i => route_change S influence locality closed sensitive (fun q => (hw q).1) i z)
  have avg := pay.moment w (fun q => (hw q).1) (fun q => (hw q).2.trans hu.2)
    (by linarith only [hm]) root 1 (by simp)
  have mean := D.psi_moment f 1
  simp only [pow_one] at mean
  norm_num at avg
  have step := D.copies.avg_le est
  rw [Law.avg_mul] at step
  have var := (D.variance_bound f).trans (mean.trans
    (step.trans (mul_le_mul_of_nonneg_left avg hu.1)))
  have scale : (2 * m + 3) * (2 * (r + 1) + 3) ^ 2 ≤ (5 * m) * (7 * r) ^ 2 :=
    mul_le_mul (by linarith only [hm])
      (pow_le_pow_left₀ (by linarith only [hr]) (by linarith only [hr]) 2)
      (sq_nonneg _) (by linarith only [hm])
  have eq : D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * 1)) = D.moment f 1 := by
    unfold Source.moment Source.power Source.centered
    simp only [(even_two_mul 1).pow_abs]
  rw [eq, D.second_moment]
  linarith only [var, mul_le_mul_of_nonneg_left scale hu.1,
    mul_nonneg (zero_le_one.trans hm) (mul_nonneg hu.1 (sq_nonneg r))]

end
end MultiTotal.Moments
