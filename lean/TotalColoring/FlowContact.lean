import TotalColoring.FlowContactWeight
import TotalColoring.FlowFree
import TotalColoring.FlowLight

/-! Polynomial incidence for the full contact weights. The weights
restricted to light contacts are used in the transfer tests. -/

namespace TotalColoring.Oriented.System.Link

open Finset Flow
open scoped Classical
noncomputable section

private theorem incidence {I : Type} [Fintype I] (f : I → ℝ) (nn : ∀ i, 0 ≤ f i)
    {d : ℕ} (step : ∀ i, f i ≠ 0 → 1 ≤ f i * d) :
    ((univ.filter fun i => f i ≠ 0).card : ℝ) ≤ (∑ i, f i) * d := by
  let T := univ.filter fun i => f i ≠ 0
  rw [sum_mul]
  calc
    _ = ∑ _i ∈ T, (1 : ℝ) := by simp [T]
    _ ≤ ∑ i ∈ T, f i * d := sum_le_sum fun i hi => step i (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => mul_nonneg (nn i) (Nat.cast_nonneg d)

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} (h : D.Link G X A j w θ B)

theorem weight_parts (i : A) :
    (univ.filter fun v => h.weight i v ≠ 0).card ≤ 100 * d ^ 2 := by
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (incidence (h.weight i) (h.weight_nn i) (h.weight_step i)).trans ?_
  refine (mul_le_mul_of_nonneg_right (h.weight_mass_on i univ) (Nat.cast_nonneg d)).trans ?_
  have small : w ≤ 1 := by linarith only [h.small, sq_nonneg (w - 1)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg (d : ℝ))]

theorem weight_touches (v : V) :
    (univ.filter fun i => h.weight i v ≠ 0).card ≤ d := by
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (incidence (fun i => h.weight i v) (fun i => h.weight_nn i v)
    (fun i => h.weight_step i v)).trans ?_
  exact (mul_le_mul_of_nonneg_right (h.weight_rows v) (Nat.cast_nonneg d)).trans_eq (one_mul _)

def light (i : A) (v : V) := if h.weight i v ≤ θ then h.weight i v else 0

theorem light_nn (i : A) (v : V) : 0 ≤ h.light i v := by
  unfold light
  split
  · exact h.weight_nn i v
  exact le_rfl

theorem light_le (i : A) (v : V) : h.light i v ≤ h.weight i v := by
  unfold light
  split
  · exact le_rfl
  exact h.weight_nn i v

theorem light_tiny (i : A) (v : V) : h.light i v ≤ θ := by
  unfold light
  split
  · assumption
  exact h.ht.le

theorem light_rows (v : V) : ∑ i, h.light i v ≤ 1 :=
  (sum_le_sum fun i _ => h.light_le i v).trans (h.weight_rows v)

theorem light_mass (i : A) : ∑ v ∈ S, h.light i v ≤ 100 * w * d :=
  (sum_le_sum fun v _ => h.light_le i v).trans (h.weight_mass i)

variable [Fintype C] {G₀ F : SimpleGraph V} {old : Classes F C} {starts : C → Finset V}
    {n₀ : ℕ} {x : Index starts → Pick V n₀} {ν : ℝ}

theorem previous_of_free (next : Classes G₀ C)
    (free : ∀ v ∈ S, ∀ c, next.free c v ↔ v ∈ ends S x c) (ok : Light S x h.light ν) :
    ∀ c i, (∑ v ∈ S.filter (next.free c), if h.weight i v ≤ θ then h.weight i v else 0) ≤ ν := by
  intro c i
  have eq : S.filter (next.free c) = ends S x c := by
    ext v
    exact ⟨fun hv => (free v (mem_filter.mp hv).1 c).mp (mem_filter.mp hv).2, fun hv =>
      mem_filter.mpr ⟨ends_sub S x c hv, (free v (ends_sub S x c hv) c).mpr hv⟩⟩
  rw [eq]
  exact ok c i

theorem previous (H : Batch G₀ S old x) (ok : Light S x h.light ν) :
    ∀ c i, (∑ v ∈ S.filter (H.switched.free c), if h.weight i v ≤ θ then h.weight i v else 0) ≤ ν :=
  h.previous_of_free H.switched (fun _ hv => H.free hv) ok

end
end TotalColoring.Oriented.System.Link
