import MultiWalk.Actual
import Mathlib.Data.Fintype.BigOperators

/-!
## Edge labels for reserve steps

A step can use a shortcut or one of the retained names joining its
endpoints. Summing over the labels recovers the transition weight,
even when some of the parallel names have been deleted.
-/

namespace MultiTotal.Walk

open Finset Matrix
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)

def namedStep (R : Finset E) (u : ℝ) (K : Matrix V V ℝ) (x y : V) : Option E → ℝ
  | none => K x y
  | some e => if e ∈ R ∩ G.bundle x y then 1 / u else 0

theorem namedStep_sum (R : Finset E) (u : ℝ) (K : Matrix V V ℝ) (x y : V) :
    (∑ e, namedStep G R u K x y e) = (actual G R u + K) x y := by
  rw [Fintype.sum_option, Matrix.add_apply, actual_apply, add_comm]
  simp only [namedStep, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem namedStep_nn (R : Finset E) {u : ℝ} {K : Matrix V V ℝ} (up : 0 < u)
    (kn : ∀ x y, 0 ≤ K x y) (x y : V) (e : Option E) :
    0 ≤ namedStep G R u K x y e := by
  cases e with
  | none => exact kn x y
  | some e =>
    rw [namedStep]
    split
    · exact div_nonneg zero_le_one up.le
    · exact le_rfl

theorem namedStep_mono {R R' : Finset E} {u : ℝ} (up : 0 < u) (K : Matrix V V ℝ)
    (sub : R ⊆ R') (x y : V) (e : Option E) :
    namedStep G R u K x y e ≤ namedStep G R' u K x y e := by
  cases e with
  | none => exact le_rfl
  | some e =>
    simp only [namedStep]
    by_cases h : e ∈ R ∩ G.bundle x y
    · have h' : e ∈ R' ∩ G.bundle x y := inter_subset_inter sub (Subset.refl _) h
      rw [ite_eq_left h, ite_eq_left h']
    rw [ite_eq_right h]
    split
    · exact div_nonneg zero_le_one up.le
    · exact le_rfl

theorem namedStep_pos (R F : Finset E) {u : ℝ} {K : Matrix V V ℝ} {x y : V} {e : E}
    (pos : 0 < namedStep G (R \ F) u K x y (some e)) :
    e ∈ R ∧ e ∉ F ∧ e ∈ G.bundle x y := by
  rw [namedStep] at pos
  split at pos
  · next h =>
      obtain ⟨hr, hb⟩ := mem_inter.mp h
      exact ⟨(mem_sdiff.mp hr).1, (mem_sdiff.mp hr).2, hb⟩
  · exact (lt_irrefl _ pos).elim

theorem namedStep_flip (R : Finset E) (u : ℝ) {K : Matrix V V ℝ} (sym : Kᵀ = K)
    (x y : V) (e : Option E) : namedStep G R u K x y e = namedStep G R u K y x e := by
  cases e with
  | none => exact congrArg (fun A : Matrix V V ℝ => A y x) sym
  | some e =>
    have eq : G.bundle x y = G.bundle y x := by
      ext z
      simp only [Graph.bundle, mem_filter]
      grind
    rw [namedStep, namedStep, eq]

end
end MultiTotal.Walk
