import TotalColoring.DivideMix
import TotalColoring.LateFinal

/-! First use weighted splitting until the degree cap is k, then spend
(k+1)^3 divisions on the batches. Every individual contact bound
survives the second stage because its palette cell only shrinks. -/

namespace TotalColoring.Divide

open Finset
open scoped Classical
noncomputable section

variable {X I C Ω : Type} [Fintype I] [Fintype X] [Fintype C] [DecidableEq C]
    {valid : ℕ → Ω → Prop} {addr : Ω → X → C} {k n : ℕ}
    (J : SimpleGraph X) [DecidableRel J.Adj] (a : I → X → ℝ)

omit [Fintype C] [DecidableEq C] in
theorem Family.inherit_fits {B : Type} [Fintype B] {w : (X → C) → B → X → ℝ}
    (W : Family w) {e e' : X → C} {tag : X → Bool} (r : Refines e e' tag)
    {s : ℝ} (fit : Fits (w e) s) : Fits (w e') s := by
  intro i
  obtain ⟨j, b, sub⟩ := W.restrict _ _ _ r i
  refine le_trans (sum_le_sum fun x _ => (sub x).trans ?_) (fit j)
  split
  · exact le_rfl
  · exact (W.range _ _ _).1

def remain (valid : ℕ → Ω → Prop) (addr : Ω → X → C) (n : ℕ) (s : ℝ)
    (i : ℕ) (z : Ω) := valid (n + i) z ∧ Fits (mix J a (addr z)) s

theorem Scheme.last_steps (D : Scheme valid addr (n + (k + 1) ^ 3))
    (W : Family (mix (C := C) J a)) (s : ℝ) :
    LateChoice.Division (fun z x => (cells J (addr z)).neighborFinset x)
      (remain J a valid addr n s) ((k + 1) ^ 3) := by
  rintro i hi z ⟨hz, fits⟩
  obtain ⟨B, inst, v, label, two, realize⟩ := D (n + i) (by omega) z hz
  refine ⟨B, v, label, two, fun f => ?_⟩
  obtain ⟨t, ht, split⟩ := realize f
  exact ⟨t, ⟨ht, W.inherit_fits split fits⟩, neighbors_subset J _ _ _ split⟩

theorem Scheme.finish (D : Scheme valid addr (n + (k + 1) ^ 3)) (hk : 4 * 85 ^ 4 ≤ k)
    {A : ℝ} (hA : 1 ≤ A) (nn : ∀ i x, 0 ≤ a i x)
    (rows : ∀ x, ∑ i, a i x ≤ A) (cap : ∀ i x, a i x ≤ 1 / A)
    (z : Ω) (init : valid 0 z)
    (start : ∀ i, ∑ x, mix J a (addr z) i x ≤ (k : ℝ) / 4 * 2 ^ n) :
    ∃ t, valid (n + (k + 1) ^ 3) t ∧ (∀ x, (cells J (addr t)).degree x ≤ 1) ∧
      ∀ p, ∑ x, paletteTest a (addr t) p x ≤ (k : ℝ) / 2 := by
  obtain ⟨s, low, step, first, last⟩ := quota_schedule k n hk
  have W := mix_family (C := C) J a hA nn rows cap
  have zero : 0 ≤ s 0 := le_trans (by norm_num) (low 0 (Nat.zero_le _))
  have fits : Fits (mix J a (addr z)) (s 0) := by
    intro i
    exact (start i).trans (first.ge.trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨y, hy, q⟩ := D.reduce W (by omega) s low step z init fits
  have bound (x) : (cells J (addr y)).degree x ≤ k := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← neighborTest_total]
    exact (q (.inl x)).trans (last.trans (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  obtain ⟨t, ⟨ht, ok⟩, small⟩ := (D.last_steps J a W (s n)).finish y ⟨hy, q⟩
    (cells J (addr y)) (fun _ => Subset.refl _) bound
  refine ⟨t, ht, ?_, fun p => (ok (.inr p)).trans last⟩
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact small x

end
end TotalColoring.Divide
