import MultiFactors.Names

/-! A class of representatives has two aggregate estimates,
the total on one shore and the signed sum on the two shores.
Each one charges a representative at most once. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

variable [Fintype V] [DecidableEq V] (T : Frame P C) {t r : ℝ}

theorem shore_error (change : ∀ x, |((G.star B x).card:ℝ) - r*(G.star A x).card| ≤ t)
    (tn : 0 ≤ t) (i : J) (b : Bool) :
    |(∑ x ∈ part P i b, ((G.star B x).card:ℝ)) -
      r*(∑ x ∈ part P i b, ((G.star A x).card:ℝ))| ≤
        ((T.layer A T.D).B i).card*t := by
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun x _ => change x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) tn
  intro x hx
  obtain ⟨_,out,cell,_⟩ := mem_filter.mp hx
  exact (T.mem_B i x).mpr ⟨out,cell⟩

theorem signed_error (change : ∀ x, |((G.star B x).card:ℝ) - r*(G.star A x).card| ≤ t)
    (i : J) : |P.signed B i - r*P.signed A i| ≤ ((T.layer A T.D).B i).card*t := by
  have eq : (T.layer A T.D).B i = univ.filter (fun x => x ∉ P.W ∧ P.cell x = some i) := by
    ext x
    simp only [T.mem_B,mem_filter,mem_univ,true_and]
  have hs : ((univ.filter (fun x => x ∉ P.W ∧ P.cell x = some i)).card:ℝ)*t =
      ∑ _x ∈ univ.filter (fun x => x ∉ P.W ∧ P.cell x = some i), t := by
    rw [sum_const,nsmul_eq_mul]
  rw [Plan.signed,Plan.signed,mul_sum,← sum_sub_distrib,eq,hs,sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∉ P.W ∧ P.cell x = some i
  · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left hx,mul_left_comm r,← mul_sub,abs_mul]
    have unit : |if P.side x then (1:ℝ) else -1| = 1 := by cases P.side x <;> norm_num
    rw [unit,one_mul]
    exact change x
  · simp [hx]

omit [Fintype V] [DecidableEq V] in
theorem home_estimate {s k μ : ℕ} {a b : ℝ} (pos : 0 < s)
    (old : 3*(s:ℝ) ≤ 16*μ*a) (change : |b-(k:ℝ)/s*a| ≤ t)
    (room : 80*μ*t ≤ (k:ℝ)) :
    7*(k:ℝ) ≤ 40*μ*b := by
  have scale := mul_le_mul_of_nonneg_left old (show 0 ≤ (k:ℝ)/s by positivity)
  have pay := mul_le_mul_of_nonneg_left (abs_le.mp change).1 (Nat.cast_nonneg (α := ℝ) μ)
  rw [mul_left_comm _ 3,div_mul_cancel₀ _ (by positivity)] at scale
  linarith only [scale,pay,room]

end
end MultiTotal.Entry
