import MultiMain.ActualInput
import MultiMain.InitialCosts
import MultiMain.MissSidesNeighbors
import MultiMain.MissDifference

/-! The neighborhood and side inequalities for the projected
matchings. Use the same initial deficits and odd-degree losses
for the signed and unsigned estimates. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Round TotalColoring.Host Protect
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r n : ℕ} (Q : G.PadGraphs P N d)
    {θ θ₁ γ η : ℝ} {X : K → Finset (G.PadVertex P N d)}
    {C : Finset (G.padHost P Q).EdgeType} {T : Finset (Finset (G.PadVertex P N d))}
    {M : Fin r → SimpleGraph (G.PadVertex P N d)} {b w q l : G.PadVertex P N d → ℕ}

def totalMiss (m : G.PadVertex P N d → ℕ) (i : I) (z : Bool) :=
  ∑ x ∈ padSide (G.padEmbed P N d) (i,z), (m x : ℝ)

structure Totals (m : G.PadVertex P N d → ℕ) (γ η : ℝ) : Prop where
  neighbors : ∀ y, (∑ x ∈ regionNeighbors G P Q y, (m x : ℝ)) ≤ (20+30/γ)*d/N
  sides : ∀ i z, totalMiss G P m i z ≤ (7*(N:ℝ)+20000/γ)*d
  difference : ∀ i, P.opposite i ≠ i →
    |totalMiss G P m i true - totalMiss G P m i false| ≤ 10*η*d + (d:ℝ)^((9:ℝ)/10)

theorem final_tests (rdy : TotalColoring.Host.Ready N d)
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ₁ η) (es : η ≤ 1)
    (reg : ∀ x, G.deg x = d) (host : ∀ v, (G.padHost P Q).deg v = d)
    (size : ∀ k, (X k).card ≤ d)
    (ns : NeighborScale d N θ γ) (ds : DifferenceScale d N γ)
    (np : 2 ≤ N) (gp : 0 < γ) (gl : γ ≤ 1) (ng : 8 ≤ (N:ℝ)*γ)
    (tiny : 4*θ+13*θ₁ < 1/(N:ℝ)) (small : 24*η/(θ*γ) ≤ 1/(N:ℝ))
    (cost : Bounds q d N θ θ₁ γ η (regionNeighbors G P Q) (padSet (G.padEmbed P N d)) X
      (fun i => P.opposite i ≠ i))
    (loss : InitialCosts G P Q l) (rd : r ≤ d) (steps : n ≤ 2*ticks d+1)
    (sub : families G P Q X ⊆ T)
    (o : FirstOutput ((G.padHost P Q).spanning C) ((G.padHost P Q).view univ) T
      (side G P N d true) (side G P N d false) (fun i => density G P d i.val)
      M b w d N n γ) (hq : ∀ x, w x ≤ q x + l x) :
    Totals G P Q (requests M) γ η := by
  constructor
  · intro y
    exact o.neighbor_sum ns np gp rd steps hq _ (sub (family_neighbors G P Q X y))
      (region_size G P Q host y) (cost.neighborhood y) (loss.region y) tiny small
  · intro i z
    have mem := family_side G P Q X i z
    exact o.side_sum ns.toSideScale np gp gl rd steps hq _ (sub mem)
      (family_size G P Q X rdy bounds host size _ mem)
      (q_side G P Q cost es rdy.pos (i,z)) (loss.side (i,z))
  · intro i paired
    let k : PairedIndex P := ⟨i,paired⟩
    have den := density_bound G P rdy.pos geom k
    have off := pad_side_difference rdy bounds reg i (density_eq G P rdy.pos i).le
    have dis := padSides_disjoint _ (G.padEmbed_sep P N d) (show (i,true) ≠ (i,false) by simp)
    exact o.difference ds gp gl np ng rd steps hq k (sub (family_side G P Q X i true))
      (sub (family_side G P Q X i false)) dis off.1 off.2 den.1 den.2
      (q_paired G P Q cost i paired) (InitialCosts.union G P Q loss i)

end
end MultiTotal.Stage
