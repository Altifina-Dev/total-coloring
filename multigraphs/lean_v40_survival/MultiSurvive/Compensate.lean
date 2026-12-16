import MultiSurvive.Credit

/-! The slack at an original vertex of a paired part pays for its
lost virtual reserve. This estimate also survives any further edge
deletions that restrict the marked names by the same set. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

private theorem compensation_arithmetic {d N m p r k : ℕ} {γ η t a b c v : ℝ}
    (scale : LateScale d N m γ η t) (psum : p+r = d+2)
    (raw : a ≤ (d:ℝ) - r - v + 2*allowance d + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2)
    (initial : (k:ℝ) - 1 ≤ b + v) (paid : b - 3*(d:ℝ)^((7:ℝ)/8) ≤ c) :
    (k:ℝ) - (2 + 7*(d:ℝ)^((7:ℝ)/8)) ≤ (p:ℝ) - a + c := by
  have one : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.cast_pos.mp scale.dp)
  have old : allowance d ≤ (d:ℝ)^((7:ℝ)/8) :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have sum : (p:ℝ) + r = d + (2:ℝ) := by exact_mod_cast psum
  linarith only [raw,initial,paid,old,scale.log,sum]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k p h m : ℕ} {Q : G.PadGraphs P N d}
    {γ η t θ ε κ δ u L : ℝ} {F : Finset E} {R R' F₀ : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "M" => narrow (H) (X) R

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : ↥(active G P N d) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}

variable (data : Joint G P Q (active G P N d) A B S e F₀ R' r h u γ η L T)
    (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (host : ∀ v, (G.padHost P Q).deg v = d) (scale : LateScale d N m γ η t)
    (changes : SiteCounts (induced (G.padHost P Q) (active G P N d))
      (fun a => narrow (G.padHost P Q) (active G P N d) (T a)) Z (testPart G P N d) m d)
    (thin : ∀ a, (induced (G.padHost P Q) (active G P N d)).Matching (Z a))
    (sep : Pairwise fun a b => Disjoint (Z a) (Z b))
    (psum : p+r = d+2)

include data c rem host scale changes thin sep psum

set_option maxHeartbeats 2400000 in
theorem Joint.pair_compensate {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    (k:ℝ) - (2 + 7*(d:ℝ)^((7:ℝ)/8)) ≤
      (p:ℝ) - ((H₀).star (uncolored Z) (original G P N d x)).card +
        ((H₀).star ((M) ∩ uncolored Z) (original G P N d x)).card :=
  compensation_arithmetic scale psum
    (data.pair_degree_raw c.setting.pads host changes thin sep hi hx)
    (c.paired_credit hi hx) (rem.marked _)

set_option maxHeartbeats 1400000 in
theorem Joint.compensate (v : ↥(X)) :
    (k:ℝ) - (2 + 7*(d:ℝ)^((7:ℝ)/8)) ≤
      (p:ℝ) - ((H₀).star (uncolored Z) v).card + ((H₀).star ((M) ∩ uncolored Z) v).card := by
  rcases c.live_or_pair v with live | ⟨i,hi,x,hx,rfl⟩
  · exact rem.live_compensate c psum v live
  · exact data.pair_compensate c rem host scale changes thin sep psum hi hx

set_option maxHeartbeats 1400000 in
theorem Joint.compensate_sub {D : Finset (H₀).EdgeType} (sub : D ⊆ uncolored Z) (v : ↥(X)) :
    (k:ℝ) - (2 + 7*(d:ℝ)^((7:ℝ)/8)) ≤
      (p:ℝ) - ((H₀).star D v).card + ((H₀).star ((M) ∩ D) v).card :=
  compensation_mono (H₀) (M) v sub (data.compensate c rem host scale changes thin sep psum v)

end
end MultiTotal.Stage
