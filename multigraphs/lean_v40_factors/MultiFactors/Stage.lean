import MultiFactors.Large
import MultiFactors.Power
import MultiFactors.Trim

/-! Temporary factors in Step 2 of Proposition 14.3. The same
power of two works for every possible stage entry. The estimate
on their union uses only the single initial trim. -/

namespace MultiTotal.Division

open Finset
open scoped Classical
noncomputable section

structure Width (p j D n : ℕ) (z L : ℝ) : Prop where
  large : Large p j D z L
  zp : 0 < z
  le : z ≤ 1
  np : 1 ≤ n
  many : b₀ p z ≤ 2^n
  high : 1 ≤ z*(stageCount D:ℝ)
  upper : D < 2*(2^n)*stageCount D
  lower : 2^n*stageCount D ≤ D

variable {p j D n d N : ℕ} {z L : ℝ}

theorem widths (p j : ℕ) (zp : 0 < z) (le : z ≤ 1) (lp : 0 < L) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ n, Width p j D n z L := by
  obtain ⟨A,h⟩ := large p j zp le lp
  obtain ⟨B,g⟩ := stage_power (b₀ p z) zp
  refine ⟨max A B,?_⟩
  intro D hd
  obtain ⟨a,b⟩ := max_le_iff.mp hd
  obtain ⟨n,np,many,high,upper,lower⟩ := g D b
  exact ⟨n,h D a,zp,le,np,many,high,upper,lower⟩

theorem Width.factors (h : Width p j D n z L) (low : 10*z*D ≤ (d:ℝ))
    (high : d ≤ D) (size : (N:ℝ) ≤ L*D) (de : Even d)
    {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {G : Graph V E} (P : Plan G J p) (A : Finset E)
    (old : P.Margins A d z) :
    let k := stageDegree d (2^n)
    0 < k ∧ Even k ∧ (Real.log D)^5 ≤ k ∧ 6*z*stageCount D ≤ (k:ℝ) ∧
      k ≤ 2*stageCount D ∧ 2^n*k + 2*(2^n) ≤ d ∧ d < 2^n*k + 4*(2^n) ∧
      ∃ F : Fin (2^n) → Finset E,
        (∀ i, P.Relative A (F i) d k N j (tolerance D)) ∧
        (Pairwise fun i j => Disjoint (F i) (F j)) ∧
        P.Good A (univ.biUnion F) d (2^n*k) N z ∧
        P.Good A (A \ univ.biUnion F) d (d-2^n*k) N z := by
  let k := stageDegree d (2^n)
  have qp : 0 < 2^n := by positivity
  obtain ⟨kp,even,room,cap,gap,remainder,trim⟩ :=
    stage_bounds h.upper.le h.lower high low h.high h.zp qp h.large.pos
  have lg : z*(Real.log D)^6 ≤ k := by
    have le : (Real.log D)^6 ≤ stageCount D := Nat.le_ceil _
    have up := mul_le_mul_of_nonneg_left le h.zp.le
    linarith only [up,room,h.high]
  have bk := (h.large.enough h.zp h.le lg).1
  have ok := stage_permitted qp even bk h.many gap
  exact ⟨kp,even,h.large.power.trans lg,room,cap,gap,remainder,
    h.large.partition h.zp h.le lg high size de even (le_trans (Nat.le_add_right _ _) gap)
      trim ok P A old⟩

end
end MultiTotal.Division
