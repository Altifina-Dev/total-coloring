import TotalColoring.ContactMomentsWalk
import TotalColoring.ScoreMoments

/-! Section 8. Even moments of a weighted sum over retained paths.
The dependency masks used for deletion can have larger total opening
rates than the ordinary conflict rows. Only the two end steps of a
resampling walk use the masks. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P V C R) {B : BitTable P R}
    (K : P → Run P R → Prop) (w : P → ℝ) (Y : Finset V) (mask : P → Finset P)

def weighted (x : Run P R) : ℝ := ∑ p, if K p x then w p else 0

def contactPrice (a b d : ℝ) (k : ℕ) :=
  let m := k * (4 * R + 3)
  Source.budget (fun _ => 1) k * (a * ((b + m) *
    ((d + m) ^ 2 * (12 * W.budgetConstant + m) ^ (4 * R)))) ^ k

theorem weighted_change (sub : W.Retained K) (rule : W.FinalRule K mask)
    (nn : ∀ p, 0 ≤ w p) (p : P) (z : Copies P (PathRecord R)) :
    |Source.change (weighted K w) p z| ≤ ∑ q,
      if W.schedule.either z q ∧
          ∃ t ∈ mask q, Link W.schedule.adj (W.schedule.either z) (2 * R) t p
        then w q else 0 := by
  rw [Source.change, weighted, weighted, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro q _
  by_cases same : K q z.1 ↔ K q (Source.flipOn {p} z).1
  · simp only [same, sub_self, abs_zero]
    split
    · exact nn q
    · exact le_rfl
  · rw [ite_eq_left (W.changed_path K mask sub rule p z q same)]
    by_cases h : K q z.1
    · have h' : ¬K q (Source.flipOn {p} z).1 := by tauto
      simp only [h, h', ite_true, ite_false, sub_zero, abs_of_nonneg (nn q), le_refl]
    · have h' : K q (Source.flipOn {p} z).1 := by tauto
      simp only [h, h', ite_true, ite_false, zero_sub, abs_neg, abs_of_nonneg (nn q), le_refl]

/-- The mask need not be symmetric if the reversed relation also
satisfies the same row bound. -/
theorem weighted_moment_of_reverse (reverse : P → Finset P)
    (hB : W.process.recipe.calibrated B) (sub : W.Retained K)
    (rule : W.FinalRule K mask) (rev : ∀ q p, p ∈ mask q ↔ q ∈ reverse p)
    {a b d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hw : ∀ p, 0 ≤ w p ∧ w p ≤ a) (hd : 0 ≤ d)
    (budget : ∀ x, ∑ p ∈ mask x, B.source.pairRate W.schedule p ≤ d)
    (back : ∀ x, ∑ p ∈ reverse x, B.source.pairRate W.schedule p ≤ d)
    (roots : ∑ p, w p * B.source.pairRate W.schedule p ≤ b) (k : ℕ) :
    B.source.law.avg (fun x =>
      |weighted K w x - B.source.law.avg (weighted K w)| ^ (2 * k)) ≤
      W.contactPrice a b d k := by
  let row : RouteCount.Row P := fun q => insert q (W.schedule.adj q)
  let L := mask :: (List.replicate (2 * R) row ++ List.replicate (2 * R) row ++ [reverse])
  have len : L.length + 1 = 4 * R + 3 := by
    simp only [L, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  have hb : 0 ≤ b := (sum_nonneg fun p _ => mul_nonneg (hw p).1
    (B.source.pair_bounds W.schedule p).1).trans roots
  have est (z : Copies P (PathRecord R)) :
      ∑ p, Source.change (weighted K w) p z ^ 2 ≤ a * RouteCount.starts (W.schedule.either z) L w :=
    RouteCount.influence_sq W.schedule.adj mask reverse (W.schedule.either z) (2 * R)
      w (fun p => Source.change (weighted K w) p z) W.schedule.symm rev
      (fun p => (hw p).1) (fun p => (hw p).2)
      (fun p => W.weighted_change K w mask sub rule (fun q => (hw q).1) p z)
  have pay := RouteCount.two_masks B.source W.schedule (k * (4 * R + 3)) R mask row reverse
    hd (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) W.budget_nn) budget (W.closed_budget hB) back
  exact pay.resampling_bound (weighted K w) w (fun p => (hw p).1)
    (fun p => (hw p).2.trans ha.2) hb ha.1 roots est k (Nat.mul_le_mul_left k len.le)

theorem weighted_moment (hB : W.process.recipe.calibrated B) (sub : W.Retained K)
    (rule : W.FinalRule K mask) (sym : ∀ q p, p ∈ mask q ↔ q ∈ mask p)
    {a b d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hw : ∀ p, 0 ≤ w p ∧ w p ≤ a) (hd : 0 ≤ d)
    (budget : ∀ x, ∑ p ∈ mask x, B.source.pairRate W.schedule p ≤ d)
    (roots : ∑ p, w p * B.source.pairRate W.schedule p ≤ b) (k : ℕ) :
    B.source.law.avg (fun x =>
      |weighted K w x - B.source.law.avg (weighted K w)| ^ (2 * k)) ≤
      W.contactPrice a b d k :=
  W.weighted_moment_of_reverse K w mask mask hB sub rule sym ha hw hd budget budget roots k

theorem score_contact_moment (hB : W.process.recipe.calibrated B) (sub : W.Retained K)
    (real : Y ⊆ W.real) (size : (Y.card : ℝ) ≤ W.degree)
    (rule : W.FinalRule K mask) (sym : ∀ q p, p ∈ mask q ↔ q ∈ mask p)
    {d : ℝ} (hd : 0 ≤ d) (budget : ∀ x, ∑ p ∈ mask x, B.source.pairRate W.schedule p ≤ d)
    (k : ℕ) :
    B.source.law.avg (fun x =>
      |W.score K Y x - B.source.law.avg (W.score K Y)| ^ (2 * k)) ≤
      W.contactPrice (2 / W.degree) (4 * W.budgetConstant) d k := by
  have eq : W.score K Y = weighted K (W.endWeight Y) := funext (W.score_paths K Y sub real)
  rw [eq]
  have ha : 0 ≤ 2 / W.degree ∧ 2 / W.degree ≤ 1 :=
    ⟨div_nonneg (by norm_num) W.positive.le,
      (div_le_iff₀ W.positive).mpr (by linarith only [W.degree_ge])⟩
  have hw (p : P) : 0 ≤ W.endWeight Y p ∧ W.endWeight Y p ≤ 2 / W.degree :=
    ⟨(W.endWeight_bounds Y p).1, (W.endWeight_bounds Y p).2.trans (W.scoreWeight_bounds Y p).2⟩
  refine W.weighted_moment K (W.endWeight Y) mask hB sub rule sym ha hw hd budget ?_ k
  refine le_trans ?_ (W.scoreWeight_doubled hB Y size)
  exact sum_le_sum fun p _ => mul_le_mul (W.endWeight_bounds Y p).2
    (B.source.pair_bounds W.schedule p).2 (B.source.pair_bounds W.schedule p).1
    (W.scoreWeight_bounds Y p).1

end
end TotalColoring.Selection.VacancyData
