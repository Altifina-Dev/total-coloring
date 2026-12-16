import MultiHolder.Menu
import MultiTransfer.Contact

/-! Contact incidence for the lighter, truncated weights. Every
nonzero weight is still at least the reciprocal of the degree.
The sum argument follows FlowContact in v66. -/

namespace TotalColoring.Oriented.System.Multilink

open Finset Extraction MultiTotal.First.Contacts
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
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} (h : D.Multilink G X A j w θ B)

include h

theorem light_step (i : A) (v : V) (ne : light G d θ X A j i v ≠ 0) :
    1 ≤ light G d θ X A j i v * d := by
  by_cases hv : v ∈ X.map j
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    rw [light_map G d θ X A j i hx] at ne ⊢
    split at ne
    · rename_i hl
      have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr (by have := h.big; omega)
      rw [ite_eq_left hl, div_mul_cancel₀ _ pos.ne']
      have nz : (i.val.filter (G.Adj x)).card ≠ 0 := by
        intro he
        exact ne (by simp [degreeTo,he])
      unfold degreeTo
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
    · exact False.elim (ne rfl)
  exact False.elim (ne (light_off G d θ X A j i hv))

theorem light_parts (i : A) :
    (univ.filter fun v => light G d θ X A j i v ≠ 0).card ≤ 100 * d ^ 2 := by
  obtain ⟨nn,mass,_,_⟩ := h.contacts.light_bounds j univ (by have := h.big; omega) h.ht
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (incidence (light G d θ X A j i) (nn i) (h.light_step i)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mass i) (Nat.cast_nonneg d)).trans ?_
  have small : w ≤ 1 := by linarith only [h.small, sq_nonneg (w - 1)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg (d : ℝ))]

theorem light_touches (v : V) :
    (univ.filter fun i => light G d θ X A j i v ≠ 0).card ≤ d := by
  obtain ⟨nn,_,rows,_⟩ := h.contacts.light_bounds j S (by have := h.big; omega) h.ht
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (incidence (fun i => light G d θ X A j i v) (fun i => nn i v)
    (fun i => h.light_step i v)).trans ?_
  exact (mul_le_mul_of_nonneg_right (rows v) (Nat.cast_nonneg d)).trans_eq (one_mul _)

end
end TotalColoring.Oriented.System.Multilink
