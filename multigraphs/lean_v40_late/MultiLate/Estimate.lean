import MultiLate.Boundary
import MultiLate.Powers

/-! Boundary counts on ordinary parts have the smaller additive error.
On paired sides the factor d/r in the starting bound is harmless
because the density is already small. -/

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

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}



structure EarlyBounds (Y : Fin r → Finset (↥((H).inside (X)))) (η : ℝ) : Prop where
  ordinary : ∀ i, P.opposite i = i → ∀ c,
    contacts G P Q Y i c ≤ density G P d i*d + 3*(d:ℝ)^((7:ℝ)/8)
  all : ∀ i c, contacts G P Q Y i c ≤ density G P d i*d + η*d
  total : ∀ i, |(∑ c, contacts G P Q Y i c) - r*density G P d i*d| ≤ (d:ℝ)^((19:ℝ)/10)

private theorem paired_cost {d r b e : ℝ} (dp : 0 < d) (pal : 3*d/4 ≤ r)
    (bp : 0 ≤ b) (le : b ≤ e) : b*d^2/r ≤ b*d + e*d/2 := by
  have rp : 0 < r := by linarith only [dp,pal]
  rw [div_le_iff₀ rp]
  have ep := bp.trans le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pal (by positivity))
  linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg d), mul_nonneg bp (sq_nonneg d)]

variable {G P Q} {m : ℕ} {Y : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}

theorem ContactBounds.early (c : ContactBounds G P Q Y m γ)
    (scale : LateScale d N m γ η t) (geom : G.Geometry P N d θ η)
    (pal : 3*(d:ℝ)/4 ≤ r) : EarlyBounds G P Q Y η := by
  have low : 0 ≤ (d:ℝ)^((7:ℝ)/8) := by positivity
  have cost : pathError d m ≤ 2*(d:ℝ)^((7:ℝ)/8) := by
    unfold pathError
    linarith only [scale.paths]
  have ordinary (i) (hi : P.opposite i = i) (j) :
      contacts G P Q Y i j ≤ density G P d i*d + 3*(d:ℝ)^((7:ℝ)/8) := by
    linarith only [c.ordinary i hi j,scale.old,cost]
  refine ⟨ordinary,?_,fun i => (c.total i).trans scale.total⟩
  intro i j
  by_cases hi : P.opposite i = i
  · linarith only [ordinary i hi j,scale.small,low]
  obtain ⟨bp,le⟩ := density_bound G P (Nat.cast_pos.mp scale.dp) geom ⟨i,hi⟩
  have pay := paired_cost scale.dp pal (b := density G P d i) bp le
  linarith only [c.paired i hi j,pay,cost,scale.two,scale.small]

end
end MultiTotal.Stage
