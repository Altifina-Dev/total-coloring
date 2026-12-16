import MultiSurvive.Exterior
import MultiSurvive.Budget
import MultiSurvive.Discard

/-!
For a shore with at least two fifths of the original degree coming
from one exterior vertex, the upper bound after absorption leaves
enough room to pay for the early changes. Every counted name is
physical and still crosses the whole selected core after discarding.
-/

namespace MultiTotal.Stage

open Finset Graph Walk TotalColoring.Host TotalColoring.Reserve
open scoped Classical

private theorem larger_cut {V E : Type} [Fintype E] {G : Graph V E} {x : V} {e : E}
    {U W : Finset V} (sub : U ⊆ W) (out : x ∉ W) (inc : G.Inc x e)
    (cut : e ∈ G.boundary U) : e ∈ G.boundary W := by
  rw [boundary,mem_filter,and_iff_right (mem_univ _)] at cut ⊢
  have xa := @sub (G.a e)
  have xb := @sub (G.b e)
  grind [Inc]

private theorem budget_exposed {p d N k j : ℕ} {θ η β b : ℝ}
    (budget : Budget p d N k θ (4*share j) η β)
    (many : 0.4*(d:ℝ) ≤ b) (cap : b ≤ (1-θ)*d) :
    (p:ℝ)/25 ≤ share j * b - 4*(d:ℝ)^((7:ℝ)/8) := by
  have nn : 0 ≤ share j := by unfold share; positivity
  linarith only [budget.outer,budget.size,mul_le_mul_of_nonneg_left many nn,
    mul_le_mul_of_nonneg_left cap nn]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

variable {G P Q} {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {R : Finset (G.padHost P Q).EdgeType} {F : Finset E}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)} {p : ℕ} {η κ δ : ℝ}
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)

variable {J : Type} {W : J → Finset (↥(active G P N d))} {l : J}
    {i : I} {x : V} {j k : ℕ} {θ β : ℝ} {small : I → Prop}

theorem exposed_names (hx : P.exterior x)
    (hw : W l = (P.part i ∪ P.part (P.opposite i)).map (f)) :
    (H₀).star (surviving G P Q R Z ∩ (H₀).boundary ((P.part i).map (f))) ((f) x) ⊆
      (H₀).boundary (W l) ∩ discard G P Q W (uncolored Z) := by
  have out : (f) x ∉ W l := by
    rw [hw,mem_map',mem_union]
    exact not_or.mpr ⟨hx i,hx (P.opposite i)⟩
  have sub : (P.part i).map (f) ⊆ W l := by
    rw [hw,map_union]
    exact subset_union_left
  intro e he
  obtain ⟨both,inc⟩ := (H₀).mem_star.mp he
  obtain ⟨remain,cut⟩ := mem_inter.mp both
  refine mem_inter.mpr ⟨larger_cut sub out inc cut,real_discard G P Q W ?_ ?_⟩
  · exact (mem_inter.mp remain).2
  · obtain ⟨t,rfl⟩ := exterior_name G P Q hx inc
    exact True.intro

include rem in
set_option maxHeartbeats 1300000 in
theorem Remaining.exposed (track : Tracks G P Q small j θ R)
    (budget : Budget p d N k θ (4*share j) η β) (hx : P.exterior x) (hi : small i)
    (many : 0.4*(d:ℝ) ≤ G.edgeTo (P.part i) x) (cap : G.edgeTo (P.part i) x ≤ (1-θ)*d)
    (scale : 6 ≤ (d:ℝ)^((7:ℝ)/8))
    (hw : W l = (P.part i ∪ P.part (P.opposite i)).map (f)) :
    (p:ℝ)/25 ≤ (((H₀).boundary (W l) ∩ discard G P Q W (uncolored Z)).card : ℝ) := by
  obtain ⟨lab,ref,cl⟩ := track.1
  have large : θ*d/4 ≤ G.edgeTo (P.part i) x := by
    linarith only [many,Nat.cast_nonneg (α := ℝ) d,
      mul_le_mul_of_nonneg_right budget.small (Nat.cast_nonneg (α := ℝ) d)]
  have split := rem.shore ref cl hx hi budget.pos.le budget.scale.gl large scale
  exact ((budget_exposed budget many cap).trans split).trans
    (Nat.cast_le.mpr (card_le_card (exposed_names (Q := Q) (R := R) (Z := Z) hx hw)))

end MultiTotal.Stage
