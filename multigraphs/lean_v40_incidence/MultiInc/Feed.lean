import MultiSurvive.Family
import MultiInc.Absorbed
import MultiInc.Rich
import MultiInc.Contact

/-! Supplies at a dominated small bipartite core. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    {G : Graph V E} {P : Parts I V} {d N r j k p : ℕ} {Q : G.PadGraphs P N d}
    {γ η t θ ε κ δ b scale ν : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}
    [DecidableRel G.underlying.Adj] {small : I → Prop}
    {O : Finset V} {W : Finset (Finset V)} {f : ↥O → Fin r ⊕ Fin p}
    {M : (G.spanning (translate G P Q (uncolored Z))).Painting (Fin p)}
    {A' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}


def Few (G : Graph V E) (P : Parts I V) (small : I → Prop) (d : ℕ) (η : ℝ) : Prop :=
  ∀ i, small i → ∃ U : Finset V, (U.card:ℝ) ≤ η*d ∧
    ∀ x ∈ P.part i, x ∉ U → ((G.star (G.keptEdges P) x).card:ℝ) ≤ η*d

set_option maxHeartbeats 2400000 in
theorem Remaining.supply {β : ℝ} (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (track : Tracks G P Q small j θ R) (budget : Budget p d N k θ (4*share j) η β)
    (dp : 0 < d) (geo : G.SmallBounds P small d θ η) (few : Few G P small d η)
    (six : 6 ≤ (d:ℝ)^((7:ℝ)/8)) (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d)
    (tiny : 6*η ≤ θ/100000*(4*share j))
    (joined : Bits.Joined G (G.keptEdges P) (translate G P Q (uncolored Z))
      (fun a => translate G P Q (Z a)) G.underlying d scale ν O W
      (paint ∘ original G P N d) M A' f)
    (h : ContactEstimates G P A' (Pick G P small d θ) d (4*share j) η)
    {i : I} (hi : small i) (pair : P.opposite i ≠ i)
    {x : V} (hx : P.exterior x)
    (high : (1-θ/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x) :
    Trade.Supply (G.spanning (G.keptEdges P)) A' (P.part i) (P.part (P.opposite i)) x p d
      (θ/100000) (4*share j) η := by
  have sm := geo.paired i hi
  have off : ¬Pick G P small d θ (P.opposite i) := by
    intro hp
    have old := hp.opposite geo
    rw [P.inv] at old
    exact high.not_gt ((old.2.resolve_left (fun a => pair a.1)).2.2 x hx)
  rw [G.edgeTo_union (P.disjoint _ _ pair.symm)] at high
  have left : θ*d/2 ≤ G.edgeTo (P.part i) x := by
    linarith only [high,geo.exterior _ sm x hx]
  have right : θ*d/2 ≤ G.edgeTo (P.part (P.opposite i)) x := by
    linarith only [high,geo.exterior _ hi x hx]
  refine ⟨joined.rich (translate_sub G P Q _) (rem.to_side track budget hx hi left six tail tiny),
    joined.rich (translate_sub G P Q _) (rem.to_side track budget hx sm right six tail tiny),?_,?_⟩
  · obtain ⟨U,sz,rest⟩ := few i hi
    exact ⟨U,sz,fun y hy out => (Nat.cast_le.mpr (Trade.late_hits A' y)).trans (rest y hy out)⟩
  · have den : density G P d (P.opposite i) ≤ η := by
      apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
      rw [partLoad,Nat.cast_sum]
      exact geo.mass _ sm
    intro l
    exact (h.other _ off l).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right den (Nat.cast_nonneg (α := ℝ) d)) le_rfl) le_rfl)

end
end MultiTotal.Stage
