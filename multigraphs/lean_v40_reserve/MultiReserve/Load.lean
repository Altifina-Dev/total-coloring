import MultiStep.Zones
import MultiStep.Stable

/-! Original boundary degrees at the paired sides. Removing the
retained names subtracts the same total at each side. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def baseDegree (N d : ℕ) (v : G.PadVertex P N d) : ℝ :=
  match v with
  | .inl x => (G.star (G.keptEdges P) x).card
  | .inr _ => 0

def originalDegree (N d : ℕ) (v : ↥(active G P N d)) : ℝ :=
  baseDegree G P N d v.val

theorem side_load (A : Finset (↥(X))) (i : I)
    (eq : A.map (put (X)) = (P.part i).map Function.Embedding.inl) :
    ∑ v ∈ A, originalDegree G P N d v = (G.partLoad P i : ℝ) := by
  change (∑ v ∈ A, baseDegree G P N d (put (X) v)) = _
  rw [← sum_map, eq, sum_map, partLoad, Nat.cast_sum]
  rfl

omit [Fintype V] [Fintype I] in
theorem paired_diff (reg : ∀ x, G.deg x = d) {i : I} (hi : P.opposite i ≠ i) :
    (G.partLoad P i : ℝ) - G.partLoad P (P.opposite i) =
      d * ((P.part i).card - ((P.part (P.opposite i)).card : ℝ)) := by
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have a := G.load_balance P reg i
  have b := G.load_balance P reg (P.opposite i)
  rw [G.retained_opposite] at b
  simp only [Parts.factor, ite_eq_right hi, ite_eq_right other] at a b
  have a' := congrArg (Nat.cast : ℕ → ℝ) a
  have b' := congrArg (Nat.cast : ℕ → ℝ) b
  simp only [Nat.cast_add, Nat.cast_mul] at a' b'
  linarith only [a', b']

omit [Fintype V] [Fintype I] in
theorem paired_small (reg : ∀ x, G.deg x = d) (geom : G.Geometry P N d θ η)
    (dp : 0 < (d : ℝ)) {i : I} (hi : P.opposite i ≠ i) :
    |((P.part i).card : ℝ) - (P.part (P.opposite i)).card| ≤ η * d := by
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have load (i : I) (hi : P.opposite i ≠ i) : (G.partLoad P i : ℝ) ≤ η * d^2 := by
    rw [partLoad, Nat.cast_sum]
    exact geom.paired i hi
  apply le_of_mul_le_mul_left _ dp
  rw [← abs_of_pos dp, ← abs_mul, abs_of_pos dp, ← paired_diff G P reg hi]
  apply abs_le.mpr
  constructor
  · linarith only [load _ other, Nat.cast_nonneg (α := ℝ) (G.partLoad P i)]
  · linarith only [load i hi, Nat.cast_nonneg (α := ℝ) (G.partLoad P (P.opposite i))]

end
end MultiTotal.Stage
