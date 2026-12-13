import TotalColoring.FlowEnds

/-! Scale the light contacts by their maximum value. A single
dyadic estimate handles all the small weights, with no bound
on the number of tight parts in the graph. -/

namespace TotalColoring.Flow

open StoppedWalk Finset Selection
open scoped Classical
noncomputable section

private theorem sum_div_const {X : Type} (S : Finset X) (f : X → ℝ) (c : ℝ) :
    (∑ x ∈ S, f x) / c = ∑ x ∈ S, f x / c := by simp only [div_eq_mul_inv, sum_mul]

variable {V C : Type} [Fintype V] [Fintype C] {S : C → Finset V} {n : ℕ}
    (live : Finset V) (x : Index S → Pick V n)

variable {P : Type} [Fintype P] (w : P → V → ℝ) {θ a τ ν : ℝ} {d m : ℕ}

def Light (ν : ℝ) := ∀ c s, ∑ y ∈ ends live x c, w s y ≤ ν

def lightTest (θ : ℝ) (r : C × P) (i : Index S) (o : Pick V n) :=
  endpoint (single live r.1 (fun y => w r.2 y / θ)) i o

variable (tp : 0 < θ) (nn : ∀ s y, 0 ≤ w s y)

include tp nn

omit [Fintype P] in
theorem light_mass (U : Table S n) (dp : 0 < d) (ta : 0 ≤ τ) (cap : U.EndCap (τ / d))
    (mass : ∀ s, ∑ y ∈ live, w s y ≤ a*d) (c : C) (s : P) :
    mean U.law (lightTest live w θ (c,s)) ≤ a * τ / θ := by
  let f (y : V) := w s y / θ
  have pos (y) : 0 ≤ f y := div_nonneg (nn s y) tp.le
  refine (U.mean_endpoint cap _ (single_nn live c pos)).trans ?_
  rw [single_sum]
  unfold f
  rw [← sum_div_const]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mass s) tp.le)
    (show 0 ≤ τ / d by positivity)).trans_eq ?_
  field_simp

omit [Fintype V] nn in
theorem light_charge (rows : ∀ y, ∑ s, w s y ≤ 1) (i : Index S) (o : Pick V n) :
    ∑ r : C × P, lightTest live w θ r i o ≤ 1 / θ := by
  rw [Fintype.sum_prod_type, sum_comm]
  by_cases long : o.2.isSome
  · by_cases inside : o.1 ∈ live
    · simp only [lightTest,endpoint,ite_eq_left long,single,inside,and_true,sum_ite_eq,
        mem_univ,ite_true]
      rw [← sum_div_const]
      exact div_le_div_of_nonneg_right (rows _) tp.le
    simp [lightTest, endpoint, single, inside, long, tp.le]
  simp [lightTest, endpoint, long, tp.le]

theorem light_tests (U : Table S n) (dp : 0 < d) (ta : 0 ≤ τ) (cap : U.EndCap (τ / d))
    (mass : ∀ s, ∑ y ∈ live, w s y ≤ a*d) (rows : ∀ y, ∑ s, w s y ≤ 1)
    (tiny : ∀ s y, w s y ≤ θ) (inc : (1/2:ℝ)^m * (1/θ) ≤ 1/128)
    (room : 32 * (a * τ / θ) + 2*m + 6 ≤ ν / θ) :
    Weighted U.law (1/128) (fun x => Light live x w ν) := by
  refine ⟨C × P, inferInstance, lightTest live w θ, fun _ => m, ?_, ?_, ?_⟩
  · intro r i o
    unfold lightTest endpoint single
    split
    · split
      · exact ⟨div_nonneg (nn _ _) tp.le, (div_le_one tp).mpr (tiny _ _)⟩
      exact ⟨le_rfl,zero_le_one⟩
    exact ⟨le_rfl,zero_le_one⟩
  · intro i o _
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (light_charge live w tp rows i o)
      (by positivity)).trans inc
  · intro y _ good c s
    have est := end_sum live y c (fun v => w s v / θ) (fun v => div_nonneg (nn s v) tp.le)
    rw [← sum_div_const] at est
    apply (div_le_div_iff_of_pos_right tp).mp
    exact (est.trans (good (c,s))).trans (by
      linarith only [light_mass live w tp nn U dp ta cap mass c s,room])

end
end TotalColoring.Flow
