import MultiSurvive.Exposed
import MultiDivision.Labels
import MultiTrade.Supply

/-! A surviving name from a dominating exterior vertex to a shore
becomes a physical edge with a late color. -/

namespace MultiTotal.Stage

open Finset Graph Walk TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {P : Parts I V} {d N r j k p : ℕ} {Q : G.PadGraphs P N d}
    {θ η β κ δ : ℝ} {small : I → Prop} {x : V} {i : I}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {R : Finset (G.padHost P Q).EdgeType} {F : Finset E}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}

private theorem payment {b : ℝ}
    (budget : Budget p d N k θ (4*share j) η β) (many : θ*d/2 ≤ b)
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (tiny : 6*η ≤ θ/100000*(4*share j)) :
    5000*(θ/100000)*p ≤ share j * b - 4*(d:ℝ)^((7:ℝ)/8) := by
  have nn : 0 ≤ share j := by unfold share; positivity
  have big : (1:ℝ) ≤ d := by
    linarith only [budget.scale.large,mul_le_mul_of_nonneg_right budget.scale.gl
      (Nat.cast_nonneg (α := ℝ) d)]
  have pow := Real.rpow_le_rpow_of_exponent_le big (show (7:ℝ)/8 ≤ 9/10 by norm_num)
  linarith only [pow,tail,mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left many nn,mul_le_mul_of_nonneg_left budget.size budget.pos.le,
    mul_nonneg (mul_nonneg budget.pos.le nn) (Nat.cast_nonneg (α := ℝ) d)]

set_option maxHeartbeats 1500000 in
theorem Remaining.to_side (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (track : Tracks G P Q small j θ R) (budget : Budget p d N k θ (4*share j) η β)
    (hx : P.exterior x) (hi : small i) (many : θ*d/2 ≤ G.edgeTo (P.part i) x)
    (six : 6 ≤ (d:ℝ)^((7:ℝ)/8))
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (tiny : 6*η ≤ θ/100000*(4*share j)) :
    5000*(θ/100000)*p ≤ (((G.star (translate G P Q (uncolored Z)) x).filter
      fun e => G.other x e ∈ P.part i).card:ℝ) := by
  obtain ⟨lab,ref,cl⟩ := track.1
  have quarter : θ*d/4 ≤ G.edgeTo (P.part i) x := by
    linarith only [many,mul_nonneg budget.pos.le (Nat.cast_nonneg (α := ℝ) d)]
  have keep := rem.shore ref cl hx hi budget.pos.le budget.scale.gl quarter six
  rw [translate_exterior_to G P Q _ hx]
  refine ((payment budget many tail tiny).trans keep).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro e he
  obtain ⟨both,inc⟩ := (H₀).mem_star.mp he
  obtain ⟨remain,cut⟩ := mem_inter.mp both
  refine mem_filter.mpr ⟨(H₀).mem_star.mpr ⟨(mem_inter.mp remain).2,inc⟩,?_⟩
  have no : (f) x ∉ (P.part i).map (f) := by rw [mem_map']; exact hx i
  have neq := (mem_filter.mp cut).2
  unfold Graph.other
  split
  · rename_i eq
    rw [eq] at neq
    tauto
  · rename_i ne
    rw [inc.resolve_left ne] at neq
    tauto

end
end MultiTotal.Stage
