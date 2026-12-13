import TotalColoring.CountPowers
import TotalColoring.ResampleJensen
import TotalColoring.EvenMoments

/-! Combine the two-copy walk count with the resampling variance
inequality. Use one common row bound for all steps. -/

namespace TotalColoring.Selection.RouteCount

open Finset
noncomputable section

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (D : Source P A) (S : Schedule P A)

omit [Fintype P] [DecidableEq P] in
theorem uniform (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (L : List (Row P))
    (bounds : ∀ N ∈ L, ∀ x, ∑ p ∈ N x, D.pairRate S p ≤ d) :
    Pays D S m L ((d + m) ^ L.length) := by
  induction L with
  | nil =>
    simp only [List.length_nil, pow_zero]
    exact .nil
  | cons N L ih =>
    rw [List.length_cons, pow_succ']
    exact .cons hd (bounds N (by simp)) (ih fun M hM => bounds M (List.mem_cons_of_mem _ hM))

/-- The order k is fixed in advance. All lower moments use the same
bound on the number of already exposed positions. -/
theorem resampling_bound (f : (P → A) → ℝ) (w : P → ℝ)
    (hw : ∀ p, 0 ≤ w p) (cap : ∀ p, w p ≤ 1) (L : List (Row P))
    {d b u : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (bounds : ∀ N ∈ L, ∀ x, ∑ p ∈ N x, D.pairRate S p ≤ d)
    (roots : ∑ p, w p * D.pairRate S p ≤ b)
    (estimate : ∀ z, ∑ p, Source.change f p z ^ 2 ≤ u * starts (S.either z) L w)
    (k : ℕ) :
    let m := k * (L.length + 1)
    D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * k)) ≤
      Source.budget (fun _ => 1) k * (u * ((b + m) * (d + m) ^ L.length)) ^ k := by
  intro m
  have eq : D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * k)) = D.moment f k := by
    unfold Source.moment Source.power Source.centered
    simp only [(even_two_mul k).pow_abs]
  rw [eq]
  apply D.moments
  intro i _ hi
  refine (D.psi_moment f i).trans ?_
  have step := D.copies.avg_le (fun z => pow_le_pow_left₀
    (sum_nonneg fun p _ => sq_nonneg _) (estimate z) i)
  simp only [mul_pow u, Law.avg_mul] at step
  refine step.trans ?_
  rw [one_mul, mul_pow u]
  exact mul_le_mul_of_nonneg_left ((uniform D S m hd L bounds).moment w hw cap hb roots
    i (Nat.mul_le_mul_right _ hi)) (pow_nonneg hu i)

end
end TotalColoring.Selection.RouteCount
