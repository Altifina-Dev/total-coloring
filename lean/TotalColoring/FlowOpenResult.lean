import TotalColoring.FlowMoved
import TotalColoring.FlowOpenChanges
import TotalColoring.FlowOpenHost

/-! The two discrepancy estimates of (afterearly) and the separate
bound on one early color. The small screening groups only enter the
one-color estimate. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System Selection Round
open scoped Classical
noncomputable section

variable {V I I₀ Z : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L τ₁ τ w θ K : ℝ} {d r n a : ℕ}
    {R : P.Rows G L d} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {D : Oriented.System (Fin r) (P.liveZone G L d) n (τ₁ / d) τ}
    {X : Finset V} {A : Finset (Finset V)}
    {link : D.Link G X A (.inl : V ↪ P.Vertex G L d) w θ K}
    {S : D.Plan link a}
    {κ ν δ' δ b θ' ν' : ℝ}
    {H : Transfers (P.Vertex G L d) (Fin r)}
    {M next : Oriented.System.Classes (P.activeGraph G R) (Fin r)}
    {F : D.Zones b} {Y : I₀ → Finset (Site (P.Vertex G L d) (Fin r) n)}
    {weight : Z → P.Vertex G L d → ℝ} {K₀ : Trial (P.Vertex G L d) (Fin r) n → Prop}
    (moved : P.Moved G R B D link S κ ν δ' H M)
    (after : D.AfterSwitch link S F H Y (P.openPaths G L d r n) (P.openCount G L d r δ) M
      weight θ' ν' K₀ next)

variable {γ s : ℝ} {w₀ : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}

include moved after in
theorem Moved.open_total (i : I) (hi : P.opposite i ≠ i) :
    let U := P.originalPart G L d i
    let W := P.originalPart G L d (P.opposite i)
    (∑ c, |next.discrepancy U W c - B.discrepancy U W c|) ≤
      (κ + 4*δ)*P.width i := by
  intro U W
  have pair : P.openCore G L d i = U ∪ W := by
    rw [openCore, ite_eq_left hi]
    rfl
  have last := after.open_total U W (moved.balanced i hi) i pair
  rw [openWidth, ite_eq_left hi] at last
  calc
    _ ≤ ∑ c, (|next.discrepancy U W c - M.discrepancy U W c| +
        |M.discrepancy U W c - B.discrepancy U W c|) :=
      sum_le_sum fun c _ => abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, add_mul, add_comm (κ * _)]
      exact add_le_add last.le (moved.changes i hi).2

include moved after in
theorem Moved.open_discrepancy (early : P.Early G R B w₀ γ s)
    (i : I) (hi : P.opposite i ≠ i) :
    let φ := next.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
    (∑ c, |φ c|) ≤ r + (κ + 4*δ)*P.width i ∧
    |∑ c, φ c| ≤ (κ + 4*δ)*P.width i + 32*d/(γ*s) + 2*(d:ℝ)^((9:ℝ)/10) := by
  intro φ
  let ψ := B.discrepancy (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
  have cost : ∑ c, |φ c - ψ c| ≤ (κ + 4*δ)*P.width i := moved.open_total after i hi
  constructor
  · calc
      _ ≤ ∑ c, (|ψ c| + |φ c - ψ c|) := sum_le_sum fun c _ => by
        have triangle := abs_add_le (ψ c) (φ c - ψ c)
        rwa [add_comm (ψ c), sub_add_cancel] at triangle
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (early.discrepancy i hi).2.1 cost
  · have dif : |(∑ c, φ c) - ∑ c, ψ c| ≤ (κ + 4*δ)*P.width i := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans cost
    rw [add_assoc ((κ + 4*δ)*P.width i)]
    refine le_trans ?_ (add_le_add dif (early.discrepancy i hi).2.2)
    simpa only [sub_add_cancel] using
      abs_add_le ((∑ c, φ c) - ∑ c, ψ c) (∑ c, ψ c)

include moved in
theorem Moved.open_single (early : P.Early G R B w₀ γ s)
    (i : I) (hi : P.opposite i ≠ i) (c : Fin r)
    (cap : let U := P.originalPart G L d i
           let W := P.originalPart G L d (P.opposite i)
           |next.discrepancy U W c - M.discrepancy U W c| ≤ (⌈P.width i / d⌉₊ : ℝ)) :
    let U := P.originalPart G L d i
    let W := P.originalPart G L d (P.opposite i)
    |next.discrepancy U W c| ≤ 2 + (11 + 6*85^4) * ⌈P.width i / d⌉₊ := by
  intro U W
  have first := (early.discrepancy i hi).1 c
  have second := (moved.changes i hi).1 c
  have last := abs_sub_le (next.discrepancy U W c) (M.discrepancy U W c)
    (B.discrepancy U W c)
  have size := abs_add_le (next.discrepancy U W c - B.discrepancy U W c)
    (B.discrepancy U W c)
  rw [sub_add_cancel] at size
  linarith only [first, second, last, size, cap]

end
end TotalColoring.Host.Parts
