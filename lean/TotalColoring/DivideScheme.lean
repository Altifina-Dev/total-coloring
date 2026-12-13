import TotalColoring.Divide

/-! Division of a finite palette. A state can contain a coloring and
its auxiliary data. Its address map identifies the current palette
class of each slot. A transition splits every class in two. -/

namespace TotalColoring.Divide

open Finset
open scoped Classical
noncomputable section

variable {X C Ω : Type} [Fintype X]

def Refines (e e' : X → C) (tag : X → Bool) :=
  ∀ x y, e' x = e' y → e x = e y ∧ tag x = tag y

def Scheme (valid : ℕ → Ω → Prop) (addr : Ω → X → C) (levels : ℕ) :=
  ∀ i < levels, ∀ z, valid i z →
    ∃ (B : Type) (_ : Fintype B) (v : X → B) (label : X → Bool ≃ Bool),
      (∀ b, (univ.filter fun x => v x = b).card ≤ 2) ∧
        ∀ f : B → Bool, ∃ z', valid (i + 1) z' ∧
          Refines (addr z) (addr z') (fun x => label x (f (v x)))

variable {I : Type} [Fintype I]

def Fits (w : I → X → ℝ) (s : ℝ) := ∀ i, ∑ x, w i x ≤ s ^ 4 + 85 * s ^ 3

def Incidence (w : I → X → ℝ) (s : ℝ) :=
  ∀ x j, ((univ.filter fun i => x ∈ block (w i) j).card : ℝ) ≤
    100 * s ^ 4 * (2 : ℝ) ^ (4 * j)

structure Family (w : (X → C) → I → X → ℝ) : Prop where
  range : ∀ e i x, 0 ≤ w e i x ∧ w e i x ≤ 1
  incidence : ∀ e s, 85 ≤ s → Fits (w e) s → Incidence (w e) s
  restrict : ∀ e e' tag, Refines e e' tag → ∀ i, ∃ j b,
    ∀ x, w e' i x ≤ if tag x = b then w e j x else 0

variable {valid : ℕ → Ω → Prop} {addr : Ω → X → C} {levels n : ℕ}
    {w : (X → C) → I → X → ℝ} (D : Scheme valid addr levels) (W : Family w)

include D W in
theorem Scheme.reduce (hn : n ≤ levels) (s : ℕ → ℝ) (low : ∀ i ≤ n, 85 ≤ s i)
    (step : ∀ i < n, 2 * s (i + 1) ^ 4 = s i ^ 4) (z : Ω) (init : valid 0 z)
    (start : Fits (w (addr z)) (s 0)) :
    ∃ t, valid n t ∧ Fits (w (addr t)) (s n) := by
  induction n with
  | zero => exact ⟨z, init, start⟩
  | succ n ih =>
    obtain ⟨y, hy, ok⟩ := ih (by omega) (fun i hi => low i (by omega))
      (fun i hi => step i (by omega))
    obtain ⟨B, inst, v, label, two, realize⟩ := D n hn y hy
    let _ := inst
    have cur := low n (by omega)
    have nonneg : 0 ≤ s (n + 1) := le_trans (by norm_num) (low _ le_rfl)
    obtain ⟨f, good⟩ := divide v label (w (addr y)) cur two
      (W.range _) ok (W.incidence _ _ cur ok) nonneg (step n (by omega))
    obtain ⟨t, ht, split⟩ := realize f
    refine ⟨t, ht, ?_⟩
    intro i
    obtain ⟨j, b, sub⟩ := W.restrict _ _ _ split i
    exact (sum_le_sum fun x _ => sub x).trans (good j b)

end
end TotalColoring.Divide
