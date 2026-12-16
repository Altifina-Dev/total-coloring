import MultiMain.StageMeans
import MultiMain.ImbalanceScale

/-! The two boundary means of a paired padding graph. The indicated
names B include the auxiliary matching, even for an edge with both ends
inside the padding graph. A directed choice is counted at each relevant
endpoint in the corresponding test. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {B : Finset E} {Y : Finset V}
    {T : Finset (Finset V)} {c m : V → ℕ} {S : V → Finset E}
    {d N r : ℕ} {γ β : ℝ}

def level (Y : Finset V) (c : V → ℕ) (j : ℕ) := Y.filter fun y => j < c y

structure Boundary (G : Graph V E) (B : Finset E) (Y : Finset V) (c : V → ℕ)
    (T : Finset (Finset V)) (d N : ℕ) (β : ℝ) : Prop where
  degree : ∀ y ∈ Y, (G.star B y).card ≤ c y
  cap : ∀ y ∈ Y, c y ≤ d
  weight : ∑ y ∈ Y, (c y : ℝ) ≤ β * (d:ℝ)^2 + 2*d
  active : (level Y c 0).card ≤ 1001*N*d
  covers : ∀ y ∈ Y, 0 < c y → Covers G B T y (c y)
  layers : ∀ j ∈ range d, level Y c j ∈ T

theorem level_sum (cap : ∀ y ∈ Y, c y ≤ d) (w : V → ℝ) :
    ∑ j ∈ range d, ∑ y ∈ level Y c j, w y = ∑ y ∈ Y, w y * c y := by
  simp only [level, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have eq : (range d).filter (fun j => j < c y) = range (c y) := by
    ext j
    rw [mem_filter, mem_range, mem_range, and_iff_right_of_imp]
    exact fun hj => hj.trans_le (cap y hy)
  rw [← sum_filter, eq, sum_const, card_range, nsmul_eq_mul, mul_comm]

private theorem boundary_bound (dp : 0 < d) (np : 0 < N) (rd : r ≤ d)
    (bn : 0 ≤ β) (gp : 0 < γ) :
    ((r:ℝ) * (β*(d:ℝ)^2 + 2*d) / ((N*d:ℕ):ℝ) + 1001*N*d*(34*err d)) / (γ*d/3) ≤
      boundaryMean d N r β γ := by
  have unit : 1 ≤ err d := by simpa [err] using err_mono dp
  have one : (1:ℝ) ≤ N := by exact_mod_cast np
  have small : (r:ℝ) ≤ (N:ℝ)^2 * err d * d := by
    have le := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one (n := 2)) unit
    exact (Nat.cast_le.mpr rd).trans (le_mul_of_one_le_left (by positivity) le)
  have tail : 6 * (r:ℝ) / (N*γ*d) ≤ 6 * N * err d / γ := by
    rw [div_le_div_iff₀ (by positivity) gp]
    linarith only [mul_le_mul_of_nonneg_right small gp.le]
  have eq : ((r:ℝ) * (β*(d:ℝ)^2 + 2*d) / ((N*d:ℕ):ℝ) + 1001*N*d*(34*err d)) / (γ*d/3) =
      3 * r * β / (N * γ) + 6 * r / (N * γ * d) + 102102 * N * err d / γ := by
    rw [Nat.cast_mul]
    field_simp
    ring
  rw [eq, boundaryMean]
  have en : 0 ≤ err d := zero_le_one.trans unit
  simp only [div_eq_mul_inv] at tail ⊢
  linarith only [tail, show 0 ≤ (r:ℝ)*β*((N:ℝ)*γ)⁻¹ by positivity,
    show 0 ≤ (N:ℝ)*err d*γ⁻¹ by positivity]

private theorem total_div {J : Type} (U : Finset J) (f : J → ℝ) (b : ℝ) :
    (∑ i ∈ U, f i / b) = (∑ i ∈ U, f i) / b := by
  simp only [div_eq_mul_inv, sum_mul]

variable [Fintype V] (bd : Boundary G B Y c T d N β)

include bd

theorem Boundary.means (dp : 0 < d) (np : 0 < N) (rd : r ≤ d)
    (bn : 0 ≤ β) (gp : 0 < γ) (inc : ∀ x, ∀ e ∈ S x, G.Inc x e)
    (miss : MissBound T m r N d) :
    expected S m (γ*d/3) (enter G B Y) ≤ boundaryMean d N r β γ ∧
    expected S m (γ*d/3) (leave B Y) ≤ boundaryMean d N r β γ := by
  have bp : 0 < γ*d/3 := by positivity
  have pay := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left bd.weight (Nat.cast_nonneg (α := ℝ) r))
      (Nat.cast_nonneg (α := ℝ) (N*d))
  have small := boundary_bound dp np rd bn gp
  have en : 0 ≤ err d := by unfold err; positivity
  constructor
  · apply (enter_mean B Y inc bp).trans
    apply le_trans _ small
    apply div_le_div_of_nonneg_right _ bp.le
    let row (y : V) := ∑ x, (m x : ℝ) * (toward G B x y).card
    have eq : ∑ y ∈ level Y c 0, row y = ∑ y ∈ Y, row y := by
      apply sum_subset (filter_subset _ _)
      intro y hy out
      have zero : G.star B y = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
        ((bd.degree y hy).trans (le_of_not_gt (fun h => out (mem_filter.mpr ⟨hy,h⟩)))))
      apply sum_eq_zero
      intro x _
      have empty : toward G B x y = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨hx, hxy⟩ := mem_filter.mp he
        obtain ⟨hb, inc⟩ := G.mem_star.mp hx
        have h : e ∈ G.star B y := G.mem_star.mpr ⟨hb, hxy ▸ (G.other_spec inc).2⟩
        rw [zero] at h
        exact notMem_empty _ h
      simp [empty]
    change (∑ y ∈ Y, row y) ≤ _
    rw [← eq]
    refine le_trans (sum_le_sum (fun y hy =>
      (bd.covers y (mem_filter.mp hy).1 (mem_filter.mp hy).2).sum miss)) ?_
    rw [sum_add_distrib, total_div, ← mul_sum, sum_const, nsmul_eq_mul]
    refine add_le_add (le_trans ?_ pay) ?_
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast bd.active) (by positivity)
  · apply (leave_mean B Y c inc bp bd.degree).trans
    apply le_trans _ small
    apply div_le_div_of_nonneg_right _ bp.le
    rw [← level_sum bd.cap]
    refine le_trans (sum_le_sum fun j hj => miss _ (bd.layers j hj)) ?_
    rw [sum_add_distrib, total_div, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have sizes : ∑ j ∈ range d, ((level Y c j).card : ℝ) = ∑ y ∈ Y, (c y : ℝ) := by
      simpa using level_sum bd.cap (fun _ => 1)
    rw [sizes]
    refine add_le_add pay ?_
    have one : (1:ℝ) ≤ N := by exact_mod_cast np
    have le : (d:ℝ) ≤ 1001*N*d :=
      le_mul_of_one_le_left (by positivity) (by linarith only [one])
    linarith only [mul_le_mul_of_nonneg_right le en,
      show 0 ≤ (d:ℝ) * err d by positivity]

end
end MultiTotal.Stage
