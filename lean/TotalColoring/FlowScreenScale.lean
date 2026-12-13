import TotalColoring.FlowAvoidScale
import TotalColoring.FlowTransferBudget
import TotalColoring.SelectionRecordBounds

/-! Scale the two losses of path selection by the size of the early
palette. The interaction charge per unit of degree vanishes when
the jump density and the walk length have been fixed. -/

namespace TotalColoring.Flow

open Selection
noncomputable section

def meetBound (n : ℕ) (γ : ℝ) :=
  (2 * (n:ℝ) + 4)^2 + ((n:ℝ) + 1) * (2 * ((n:ℝ) + 1) * (5/γ))

structure ScreenBudget (n d : ℕ) (γ t ε u : ℝ) : Prop where
  positive : 0 < γ
  base : 0 < d
  misses : 2 * Restore.allowance d ≤ ε / 100 * d
  collision : u^2 * meetBound n γ ≤ ε / 400 * d
  terminal : u^2 * (3 * t) ≤ ε / 400

variable {γ t ε u : ℝ} {n d : ℕ}

theorem screen_budget (n : ℕ) (gp : 0 < γ) (ep : 0 < ε)
    (tiny : u^2 * (3*t) ≤ ε / 400) :
    ∃ D : ℕ, ∀ d ≥ D, ScreenBudget n d γ t ε u := by
  obtain ⟨A,low⟩ := avoid_scale 0 gp (show 0 < ε / 200 by positivity)
  obtain ⟨B,high⟩ := exists_nat_ge ((u^2 * meetBound n γ)/(ε / 400))
  refine ⟨max 1 (max A B), ?_⟩
  intro d hd
  obtain ⟨one,m⟩ := max_le_iff.mp hd
  obtain ⟨a,b⟩ := max_le_iff.mp m
  have large := (div_le_iff₀ (by positivity : 0 < ε / 400)).mp (high.trans (Nat.cast_le.mpr b))
  refine ⟨gp,one,?_,large.trans_eq (mul_comm _ _),tiny⟩
  have paid := low d a 0 (Nat.zero_le _)
  rw [Nat.cast_zero,zero_mul,add_zero] at paid
  have le : Restore.allowance d ≤ Round.eighth d :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) (by norm_num)
  linarith only [le,paid]

variable (h : ScreenBudget n d γ t ε u)
include h

theorem ScreenBudget.few {s x : ℝ} (sp : 0 ≤ s) (sl : s ≤ 2)
    (miss : x ≤ Restore.allowance d) : s * x / d ≤ ε / 100 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr h.base)]
  have nn : 0 ≤ Restore.allowance d := Real.rpow_nonneg (by positivity) _
  exact ((mul_le_mul_of_nonneg_left miss sp).trans
    (mul_le_mul_of_nonneg_right sl nn)).trans h.misses

theorem ScreenBudget.encounters {r : ℕ} (rd : r ≤ d) :
    (2 * (n:ℝ) + 4)^2 + ((n:ℝ) + 1) * (r * (2 * ((n:ℝ) + 1) * (5/(γ*d)))) ≤
      meetBound n γ := by
  have gp := h.positive
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr h.base
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd)
    (by positivity : 0 ≤ 2 * ((n:ℝ)+1) * (5/(γ*d)))).trans_eq (by field_simp)

theorem ScreenBudget.pay {s τ a : ℝ} {r : ℕ}
    (sp : 0 ≤ s) (sl : s ≤ 2) (tp : 0 ≤ τ) (ep : 0 < ε)
    (rate : s*r/d ≤ 1) (rd : r ≤ d) (up : 0 ≤ u) (pos : 0 ≤ a + 3*t*d)
    (le : a ≤ meetBound n γ) :
    u / d * r * (u / d * (a + 3*t*d)) + s/d * (r*τ + ε/400*d) ≤
      τ + 3 * 0 / 10 + ε / 100 := by
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr h.base
  have transfer := protect_budget h.base sp sl tp (by positivity : 0 ≤ ε/400)
    rate (le_refl (ε/400*d))
  have encounter : u / d * r * (u / d * (a + 3*t*d)) ≤ ε / 200 := by
    calc
      _ ≤ u / d * d * (u / d * (a + 3*t*d)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rd)
          (by positivity)) (mul_nonneg (by positivity) pos)
      _ = (u^2 * a + u^2 * (3*t) * d) / d := by field_simp
      _ ≤ ε / 200 := by
        rw [div_le_iff₀ dp]
        linarith only [(mul_le_mul_of_nonneg_left le (sq_nonneg u)).trans h.collision,
          mul_le_mul_of_nonneg_right h.terminal dp.le]
  linarith only [encounter,transfer]

end
end TotalColoring.Flow
