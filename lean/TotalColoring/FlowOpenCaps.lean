import TotalColoring.FlowOpenTests

/-! The opening mean is bounded independently of degree for the two
visit tests. For a terminal core it is proportional to the larger
side, with enough slack for the linear alternative. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C I : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n : ℕ} {T τ : ℝ} (D : System C S n T τ)
    (part core : I → Finset V)

def openMean (L Λ : ℝ) (n : ℕ) := 4002*L*Λ*(2*(n:ℝ)+4)

theorem open_caps {L Λ δ : ℝ} {d : ℕ} (width : I → ℝ)
    (lp : 1 ≤ L) (nn : 0 ≤ Λ) (dp : 0 < d) (rd : Fintype.card C ≤ d)
    (small : ∀ i, ((part i).card : ℝ) ≤ 4002*L*d)
    (away : ∀ i, Disjoint (core i) S)
    (low : ∀ i, 9/10*(d:ℝ) ≤ width i)
    (size : ∀ i, ((core i).card : ℝ) ≤ 2*width i)
    (weight : ∀ i c, ∑ y ∈ core i, ∑ z, D.R c y z ≤ D.t*width i)
    (tp : 0 ≤ D.t) (budget : Λ*D.t ≤ δ/10) (i : OpenIndex V C I) :
    OpenCap d (openCount d δ width i) (openMean L Λ n) δ
      (Λ * (∑ p ∈ openPaths part core n i, full S D.weights p) / d) := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have colors : (Fintype.card C : ℝ) ≤ d := Nat.cast_le.mpr rd
  have cost {a b : ℝ} (h : a ≤ b * (2*(n:ℝ)+4)) (le : b ≤ 4002*L*d) :
      Λ*a/d ≤ openMean L Λ n := by
    rw [div_le_iff₀ pos]
    refine le_trans (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right le (by positivity))) nn) ?_
    unfold openMean
    exact le_of_eq (by ring)
  rcases i with x | (⟨c,i⟩ | i)
  · refine .inl ⟨cost (open_vertex_mass part core n D x) (colors.trans ?_), le_rfl⟩
    exact le_mul_of_one_le_left pos.le (by linarith only [lp])
  · exact .inl ⟨cost (open_part_mass part core n D c i) (small i), le_rfl⟩
  · have mp : 0 ≤ width i := (by positivity : 0 ≤ 9/10*(d:ℝ)).trans (low i)
    refine .inr ⟨width i, low i, ?_, Nat.floor_le_ceil _⟩
    rw [div_le_iff₀ pos]
    have cap := open_core_mass part core n D i (away i) (size i) (weight i)
    refine le_trans (mul_le_mul_of_nonneg_left
      (cap.trans (mul_le_mul_of_nonneg_right colors (by positivity))) nn) ?_
    linarith only [mul_le_mul_of_nonneg_right budget (mul_nonneg mp pos.le)]

end
end TotalColoring.Oriented.System
