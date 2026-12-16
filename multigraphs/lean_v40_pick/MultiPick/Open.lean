import MultiSelected.Open

/-! Scale the nominal width by μ and divide the tolerance by
the same number. All integer thresholds for the actual tests
are unchanged. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I : Type} [Fintype I] [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R)

variable [DecidableEq I] {L δ : ℝ} {a : ℕ}

theorem mixed_open_bounds {μ : ℕ} (mp : 0 < μ) (part core : I → Finset V) (width : I → ℝ)
    (lp : 1 ≤ L) (rd : Fintype.card C ≤ d) (support : D.RowSupport a)
    (small : ∀ i, ((part i).card : ℝ) ≤ 4002*L*d)
    (large : ∀ i, ((core i).card : ℝ) ≤ 4002*L*d)
    (few : ∀ x, (univ.filter fun i => x ∈ part i).card ≤ 1)
    (pairs : ∀ x, (univ.filter fun i => x ∈ core i).card ≤ 2)
    (away : ∀ i, Disjoint (core i) S)
    (low : ∀ i, 0.49*(d:ℝ) ≤ μ * width i)
    (size : ∀ i, ((core i).card : ℝ) ≤ 2*width i)
    (weight : ∀ i c, ∑ y ∈ core i, ∑ z, D.R c y z ≤ D.t*width i)
    (tp : 0 ≤ D.t) (budget : lambdaBeta T.epsilon T.gamma*D.t ≤ (δ/μ)/20) :
    D.MultiOpenBounds h T (openPaths part core n) (openCount d δ width)
      (openMean L (lambdaBeta T.epsilon T.gamma) n) (δ/μ/2)
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n a)) (2*(2*n+4)+2) := by
  have pos : 0 < (μ:ℝ) := Nat.cast_pos.mpr mp
  have one : 1 ≤ (μ:ℝ) := Nat.one_le_cast.mpr mp
  have wide (i) : width i ≤ μ * width i := by
    have wn : 0 ≤ width i := by linarith only [size i, Nat.cast_nonneg (α := ℝ) (core i).card]
    exact le_mul_of_one_le_left wn one
  have eq : openCount d (δ / μ) (fun i => μ * width i) = openCount d δ width
      (C := C) (V := V) := by
    funext i
    rcases i with x | (p | i)
    · rfl
    · rfl
    rw [openCount, openCount, show 4*(δ/μ)*(μ*width i) = 4*δ*width i by field_simp]
  rw [← eq]
  exact D.multi_open_bounds h T part core _ lp rd support small large few pairs away low
    (fun i => (size i).trans (mul_le_mul_of_nonneg_left (wide i) (by norm_num)))
    (fun i c => (weight i c).trans (mul_le_mul_of_nonneg_left (wide i) tp)) tp budget

end
end TotalColoring.Oriented.System
