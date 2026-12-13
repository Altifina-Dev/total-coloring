import TotalColoring.ResamplingBound

/-! Control a resampling moment with separate bounds for different
steps of the influence walk. The two masks occur at its ends. The
intermediate steps use only the ordinary conflict relation. -/

namespace TotalColoring.Selection.RouteCount

open Finset
noncomputable section

variable {P A : Type} [Fintype A] {D : Source P A} {S : Schedule P A}
    {m : ℕ} {L : List (Row P)} {t : ℝ}

theorem Pays.prepend (pay : Pays D S m L t) (N : Row P) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ x, ∑ p ∈ N x, D.pairRate S p ≤ b) (n : ℕ) :
    Pays D S m (List.replicate n N ++ L) ((b + m) ^ n * t) := by
  induction n with
  | zero => simpa only [List.replicate_zero, List.nil_append, pow_zero, one_mul] using pay
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, pow_succ', mul_assoc]
    exact .cons hb bound ih

theorem two_masks (D : Source P A) (S : Schedule P A) (m R : ℕ)
    (mask row reverse : Row P) {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (first : ∀ x, ∑ p ∈ mask x, D.pairRate S p ≤ d)
    (middle : ∀ x, ∑ p ∈ row x, D.pairRate S p ≤ b)
    (last : ∀ x, ∑ p ∈ reverse x, D.pairRate S p ≤ d) :
    Pays D S m (mask :: (List.replicate (2 * R) row ++
      List.replicate (2 * R) row ++ [reverse])) ((d + m) ^ 2 * (b + m) ^ (4 * R)) := by
  have back : Pays D S m [reverse] ((d + m) * 1) := .cons hd last .nil
  have inner := back.prepend row hb middle (4 * R)
  rw [← List.replicate_add, show 2 * R + 2 * R = 4 * R by omega,
    show (d + m) ^ 2 * (b + m) ^ (4 * R) =
      (d + m) * ((b + m) ^ (4 * R) * ((d + m) * 1)) by ring]
  exact .cons hd first inner

variable [Fintype P] [DecidableEq P]

/-- The same walk estimate is valid at all moment orders up to k.
The bound m on exposed positions is fixed before the induction. -/
theorem Pays.resampling_bound (pay : Pays D S m L t) (f : (P → A) → ℝ) (w : P → ℝ)
    (hw : ∀ p, 0 ≤ w p) (cap : ∀ p, w p ≤ 1) {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (roots : ∑ p, w p * D.pairRate S p ≤ b)
    (estimate : ∀ z, ∑ p, Source.change f p z ^ 2 ≤ u * starts (S.either z) L w)
    (k : ℕ) (size : k * (L.length + 1) ≤ m) :
    D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * k)) ≤
      Source.budget (fun _ => 1) k * (u * ((b + m) * t)) ^ k := by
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
  exact mul_le_mul_of_nonneg_left (pay.moment w hw cap hb roots
    i ((Nat.mul_le_mul_right _ hi).trans size)) (pow_nonneg hu i)

end
end TotalColoring.Selection.RouteCount
