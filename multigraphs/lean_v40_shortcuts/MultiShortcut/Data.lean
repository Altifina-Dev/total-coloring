import MultiShortcut.Edges

/-! Hypotheses on the expanded reserve. Its row and entry
estimates also give lower bounds for the shortcut contribution
to a cut through any one core. -/

namespace MultiTotal.Shortcut

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {A B : I → Finset V} {S : Finset V}
    {d γ u L : ℝ} {μ : ℕ}

def error (d γ L : ℝ) (μ : ℕ) := max (5/(γ*d)) (L/(2*(1/(10*(μ:ℝ)))*d))

structure Data (G : Graph V E) (R : Finset E) (A B : I → Finset V)
    (S : Finset V) (d γ u L : ℝ) (μ : ℕ) : Prop where
  dp : 0 < d
  gp : 0 < γ
  gl : γ ≤ 1
  mp : 0 < μ
  large : 1 ≤ L
  base : γ*d/5 ≤ u
  mult : ∀ x y, (R ∩ G.bundle x y).card ≤ μ
  deg : ∀ x, ((G.star R x).card:ℝ) ≤ u
  live : ∀ x ∈ S, u-1 ≤ ((G.star R x).card:ℝ)
  zones : Zones A B S
  size : ∀ i, 8*(1/(10*(μ:ℝ)))*d ≤ width (A i) (B i)
  ratio : ∀ i, (B i).Nonempty → 0.9*width (A i) (B i) ≤ min ((A i).card:ℝ) (B i).card
  low : ∀ i, ∀ x ∈ A i ∪ B i, 0.999 ≤ remain (actual G R u) x
  gap : ∀ i, (B i).Nonempty →
    |(∑ x ∈ A i, remain (actual G R u) x) - ∑ x ∈ B i, remain (actual G R u) x| ≤ L

namespace Data

variable (h : Data G R A B S d γ u L μ)

local notation "T" => actual G R u
local notation "b" => remain (T)
local notation "Q" => reserve A B (T)

include h

omit [Fintype I] in
theorem up : 0 < u := lt_of_lt_of_le (div_pos (mul_pos h.gp h.dp) (by norm_num)) h.base

omit [Fintype I] in
theorem base_kernel : Kernel (T) := actual_kernel G R h.up h.deg

omit [Fintype I] in
theorem top (x : V) : (b) x ≤ 1 :=
  sub_le_self _ (sum_nonneg fun y _ => h.base_kernel.nn x y)

omit [Fintype I] in
theorem nn (x : V) : 0 ≤ (b) x := sub_nonneg.mpr (h.base_kernel.row x)

omit [Fintype I] in
theorem positive (i : I) : 0 < width (A i) (B i) := by
  have mp := h.mp
  have dp := h.dp
  exact lt_of_lt_of_le (by positivity) (h.size i)

theorem rows : Kernel (Q) ∧ ∀ x, 1-error d γ L μ ≤ ∑ y, (Q) x y := by
  have mp := h.mp
  have dp := h.dp
  have lp : 0 < 1/(10*(μ:ℝ)) := by positivity
  have low := fun i => (mass (h.low i) h.top).1
  have pos (i : I) : 0 < max (∑ x ∈ A i, (b) x) (∑ x ∈ B i, (b) x) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (h.positive i)) (low i)
  have pay := fun i => (loss dp lp h.large (h.size i) (low i)).2
  have lim : L/(2*(1/(10*(μ:ℝ)))*d) ≤ error d γ L μ := le_max_right _ _
  have paid (i : I) := (pay i).trans (mul_le_mul_of_nonneg_right lim (pos i).le)
  refine completed A B S (T) h.zones h.base_kernel ?_ pos ?_ ?_
  · intro x hx
    rw [actual_row,le_div_iff₀ h.up]
    have bound : 1/u ≤ 5/(γ*d) := by
      rw [div_le_div_iff₀ h.up (mul_pos h.gp h.dp)]
      linarith only [h.base]
    have cover := (div_le_iff₀ h.up).mp (bound.trans
      (show 5/(γ*d) ≤ error d γ L μ from le_max_left _ _))
    linarith only [cover,h.live x hx]
  · intro i ord
    have q := h.large.trans (paid i)
    rw [mass_one ord h.nn] at q
    exact q
  exact fun i pair => (h.gap i pair).trans (paid i)

theorem link {i : I} {x y : V} (e : Link A B i x y) :
    0.99 ≤ width (A i) (B i)*(Q) x y := by
  have a := edge h.zones h.nn h.top (h.low i) (h.positive i) e
  exact a.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h.base_kernel.nn x y))
    (h.positive i).le)

theorem cap (x y : V) : (Q) x y ≤ 100*(μ:ℝ)/(γ*d) := by
  have a := actual_cap_of G R h.up.le h.mult x y
  rw [reserve,Matrix.add_apply]
  by_cases zero : extra A B (b) x y = 0
  · rw [zero,add_zero]
    have dp := h.dp
    have mp := Nat.cast_pos (α := ℝ) |>.mpr h.mp
    have bound := point dp h.gp h.gl mp h.base
      (le_refl (8*(1/(10*(μ:ℝ)))*d))
    exact a.trans ((le_add_of_nonneg_right (by positivity)).trans bound)
  obtain ⟨i,e⟩ := support zero
  have cost := (edge h.zones h.nn h.top (h.low i) (h.positive i) e).2
  exact (add_le_add a cost).trans (point h.dp h.gp h.gl (Nat.cast_pos.mpr h.mp) h.base (h.size i))

end Data
end
end MultiTotal.Shortcut
