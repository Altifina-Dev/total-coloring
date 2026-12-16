import MultiSurvive.Paired
import MultiSurvive.Exposed
import MultiSurvive.Family

/-! The selected sets meet the assignment tests. The exterior
witness can lie at either one of the two shores. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k p h m : ℕ} {Q : G.PadGraphs P N d}
    {β γ η t θ ε κ δ u L : ℝ} {F : Finset E} {R R' F₀ : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "M" => narrow (H) (X) R

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : ↥(active G P N d) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}

variable {small : I → Prop} {J : Type}

variable [DecidableRel G.underlying.Adj]

local notation "f" => original G P N d

variable (W : J → Finset (↥(active G P N d))) {l : J}
    (geo : G.SmallBounds P small d θ η) (track : Tracks G P Q small j θ R)
    (budget : Budget p d N k θ (4*share j) η β)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (large : 6 ≤ (d:ℝ)^((7:ℝ)/8))

local notation "D" => discard G P Q W (uncolored Z)

include geo track budget rem large

omit [Fintype K] in
theorem visible_cut {i : I} (hi : small i) (vis : Visible G P d i)
    (eq : W l = (P.part i ∪ P.part (P.opposite i)).map (f)) :
    (p:ℝ)/25 ≤ (((H₀).boundary (W l) ∩ (D)).card:ℝ) := by
  obtain ⟨x,hx,left|right⟩ := vis
  · exact rem.exposed track budget hx hi (left.trans (G.degreeTo_le_edges _ _))
      (geo.exterior i hi x hx) large eq
  · have ho := geo.paired i hi
    have other : W l = (P.part (P.opposite i) ∪ P.part (P.opposite (P.opposite i))).map (f) := by
      rw [P.inv,union_comm]
      exact eq
    exact rem.exposed track budget hx ho (right.trans (G.degreeTo_le_edges _ _))
      (geo.exterior _ ho _ hx) large other

set_option maxHeartbeats 1300000 in
theorem tests (c : Common G P Q A B S R R' F θ η (4*share j) t ε j k r)
    (thin : ∀ a, (H₀).Matching (Z a)) (sep : Pairwise fun a b => Disjoint (Z a) (Z b))
    (psum : p+r = d+2) (tiny : 400*θ < 4*share j)
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (cost : κ + 4*δ ≤ (4*share j)/10000)
    {i : I} (hi : Pick G P small d θ i)
    (eq : W l = (P.part i ∪ P.part (P.opposite i)).map (f)) :
    Attach.Branch (H₀) (D) (W l) p d η := by
  rcases hi.2 with ⟨fix,_⟩ | ⟨pair,vis,_⟩
  · exact ordinary_test W (uncolored Z) geo budget.scale tiny hi.1 fix eq
  · have cut := visible_cut W geo track budget rem large hi.1 vis eq
    exact paired_test W geo budget.scale tiny c rem thin sep psum tail cost hi.1 pair eq
      (le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) p]) cut)

end
end MultiTotal.Stage
