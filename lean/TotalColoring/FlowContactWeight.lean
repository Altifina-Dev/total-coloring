import TotalColoring.RouteMenu
import TotalColoring.KempeMass

/-! Contact weights on the host. A vertex outside the embedded
exterior has weight zero. Each nonzero weight is at least 1/d. -/

namespace TotalColoring.Oriented.System.Link

open Finset Extraction
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ}

def weight (_h : D.Link G X A j w θ B) (i : A) (v : V) :=
  ∑ x ∈ X, if j x = v then contactWeight G d A i x else 0

variable (h : D.Link G X A j w θ B)

theorem weight_nn (i : A) (v : V) : 0 ≤ h.weight i v := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact contactWeight_nonneg G d A i x
  exact le_rfl

theorem weight_match (i : A) (x : Z) (hx : x ∈ X) :
    h.weight i (j x) = contactWeight G d A i x := by
  rw [weight, sum_eq_single_of_mem x hx]
  · exact ite_eq_left rfl
  exact fun y _ ne => ite_eq_right (j.injective.ne ne)

theorem weight_off (i : A) (v : V) (out : v ∉ X.map j) : h.weight i v = 0 :=
  sum_eq_zero fun x hx => ite_eq_right fun eq => out (mem_map.mpr ⟨x, hx, eq⟩)

theorem weight_rows (v : V) : ∑ i, h.weight i v ≤ 1 := by
  by_cases hv : v ∈ X.map j
  · obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    simp_rw [fun i => h.weight_match i x hx]
    exact h.contacts.weight_row ((by decide : 0 < 5).trans_le h.big) x
  simp [fun i => h.weight_off i v hv]

theorem weight_mass_on (i : A) (Y : Finset V) : ∑ v ∈ Y, h.weight i v ≤ 100 * w * d := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr ((by decide : 0 < 5).trans_le h.big)
  calc
    _ ≤ ∑ v, h.weight i v := sum_le_sum_of_subset_of_nonneg (subset_univ Y)
      fun v _ _ => h.weight_nn i v
    _ = ∑ v ∈ X.map j, h.weight i v :=
      (sum_subset (subset_univ _) fun v _ out => h.weight_off i v out).symm
    _ = ∑ x ∈ X, contactWeight G d A i x := by
      rw [sum_map]
      exact sum_congr rfl fun x hx => h.weight_match i x hx
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ dp
      rw [sum_mul]
      simp only [contactWeight, div_mul_cancel₀ _ dp.ne']
      exact (h.contacts.bound i.val i.property).trans_eq (by ring)

theorem weight_mass (i : A) : ∑ v ∈ S, h.weight i v ≤ 100 * w * d :=
  h.weight_mass_on i S

theorem weight_step (i : A) (v : V) (nz : h.weight i v ≠ 0) : 1 ≤ h.weight i v * d := by
  have hit : v ∈ X.map j := by_contra fun out => nz (h.weight_off i v out)
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hit
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr ((by decide : 0 < 5).trans_le h.big)
  rw [h.weight_match i x hx, contactWeight] at nz ⊢
  rw [div_mul_cancel₀ _ dp.ne', degreeTo]
  have ne : (i.val.filter (G.Adj x)).card ≠ 0 := by
    intro zero
    exact nz (by simp [degreeTo, zero])
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne

end
end TotalColoring.Oriented.System.Link
