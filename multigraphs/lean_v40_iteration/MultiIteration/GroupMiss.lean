import MultiFactors.Estimates
import MultiFactors.Names

/-! Misses on grouped cores are read before discarding auxiliary
pairs. The expected total is prescribed by the law. The difference
between opposite shores also includes the deficit in its edge rate. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Rounding TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

private theorem scale_gap {D n : ℕ} {a t e η : ℝ}
    (np : 0 < n) (dn : D ≤ n) (en : 0 ≤ η)
    (close : |t-a| ≤ e) (cap : |a| ≤ 2*η*D) :
    |a - (1-1/(n:ℝ))*t| ≤ e + 2*η := by
  have rn : 0 ≤ 1-1/(n:ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast np) (Nat.cast_nonneg _))
  rw [show a - (1-1/(n:ℝ))*t = (1-1/(n:ℝ))*(a-t)+a/n by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg rn,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))).trans close
  · rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),div_le_iff₀ (by positivity)]
    exact cap.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dn) (by positivity))

private theorem total_error {a b x y t u : ℝ}
    (left : |a-x| ≤ 17*u) (right : |b-y| ≤ 17*u) (eq : x+y = t) :
    |a+b-t| ≤ 34*u := by
  rw [← eq,show a+b-(x+y) = (a-x)+(b-y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add left right).trans_eq (by ring))

private theorem gap_error {a b x y t u : ℝ}
    (left : |a-x| ≤ 17*u) (right : |b-y| ≤ 17*u) (gap : |x-y| ≤ t) :
    |a-b| ≤ t + 34*u := by
  rw [show a-b = (x-y)+((a-x)-(b-y)) by ring]
  exact (abs_add_le _ _).trans (add_le_add gap
    ((abs_sub _ _).trans ((add_le_add left right).trans_eq (by ring))))

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] {T : Frame P C}
    {k q N j : ℕ} {b η : ℝ} {A : Finset E} {F : Fin q → Finset E}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)

def pooledLoss (Y : Finset V) : ℝ :=
  ∑ c, losses ((pool G (T.layers F k) s.law).view (s.M c)) Y

theorem pooledLoss_close {Y : Finset V} (hy : Y ∈ H) :
    |pooledLoss s Y - goal (fun c => (s.law c).m) Y| ≤ 17 * err T.D :=
  s.rounded.miss Y hy

theorem group_miss (h : T.Supply A F k) (i : J)
    (l : part P i true ∈ H) (r : part P i false ∈ H) :
    |pooledLoss s (part P i true) + pooledLoss s (part P i false) -
      (q:ℝ)*(1.25*(T.size i:ℝ)/T.D)| ≤ 34*err T.D := by
  apply total_error (pooledLoss_close s l) (pooledLoss_close s r)
  unfold goal
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : Fin q, 1.25*(T.size i:ℝ)/T.D := by
      refine sum_congr rfl fun c _ => ?_
      have dis : Disjoint (part P i true) (part P i false) := (h.base c).dis i
      rw [← sum_union dis]
      exact (s.law c).assigned.mass i
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

private theorem factor_gap (tracks : ∀ c, T.Track (F c) k j b T.ε)
    (gr : T.Ground j b η) (i : J) (ne : (part P i false).Nonempty) (c : Fin q) :
    |(∑ x ∈ part P i true, (s.law c).m x) - ∑ x ∈ part P i false, (s.law c).m x| ≤
      b+T.ε+2*η := by
  have gap := (s.law c).assigned.gap i ne
  change (∑ x ∈ part P i true, (s.law c).m x) - (∑ x ∈ part P i false, (s.law c).m x) =
    (((part P i true).card:ℝ) - (part P i false).card) -
    ((∑ x ∈ part P i true, (1-1/(T.n:ℝ))/k * (G.star (F c) x).card) -
      ∑ x ∈ part P i false, (1-1/(T.n:ℝ))/k * (G.star (F c) x).card) at gap
  rw [gap,gr.diff i ne,← mul_sum,← mul_sum,← mul_sub,← signed_eq]
  rw [show (1-1/(T.n:ℝ))/k * P.signed (F c) i =
    (1-1/(T.n:ℝ))*(P.signed (F c) i/k) by ring]
  exact scale_gap (gr.dp.trans_le gr.dn) gr.dn gr.eta ((tracks c).signs i ne) (gr.imbalance i ne)

theorem group_gap (tracks : ∀ c, T.Track (F c) k j b T.ε) (gr : T.Ground j b η)
    (i : J) (ne : (part P i false).Nonempty)
    (l : part P i true ∈ H) (r : part P i false ∈ H) :
    |pooledLoss s (part P i true) - pooledLoss s (part P i false)| ≤
      q*(b+T.ε+2*η) + 34*err T.D := by
  apply gap_error (pooledLoss_close s l) (pooledLoss_close s r)
  unfold goal
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin q, (b+T.ε+2*η) := sum_le_sum fun c _ => factor_gap s tracks gr i ne c
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

end
end MultiTotal.Iteration
