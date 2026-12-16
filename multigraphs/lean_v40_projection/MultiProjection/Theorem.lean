import MultiProjection.Project
import MultiIteration.Theorem

/-! All stages including the final partial one from the estimates
on the initial doubled graph. The prescribed family of tests is
fixed before any of the selections made by this run. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers TotalColoring.Split
open Iteration
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] [Fintype J] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    [DecidableEq J] [Fintype I]

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}
variable [Fintype C] [DecidableEq C]

set_option maxHeartbeats 1000000 in
theorem selections (t : ℕ) (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (ok : T.Legal A)
    (tr : T.Track A g j (2*b/3) (5/((T.D-1:ℕ):ℝ)+(T.D:ℝ)^(-(1:ℝ)/8)/z))
    (up : g ≤ T.D) (even : Even g) (room : 10*z*T.D+(t:ℝ) ≤ g)
    (past : ∀ x, (G.star (univ \ T.A) x).card ≤ 1)
    (ends : ∀ x y, Switch.pair L Z x y → x ∈ T.pad ∧ y ∈ T.pad ∧ T.tag x = T.tag y)
    (mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y).card ≤ T.μ) :
    ∃ idx : V → Option (Fin p),
      let M := Switch.initial G univ L Z h.shore.sep
      let T' := Switch.slotFrame T (Graph.simpleNames M) idx
      let L' := fun ki : Unit × I => (L ki.2).map (put ki.1)
      let Z' := fun ki : Unit × I => (Z ki.2).map (put ki.1)
      ∃ s : ℕ, 0 < s ∧ s ≤ 2*stageCount T.D+1 ∧
        ∃ (M' : Fin t → _), ∃ D, Result T' L' Z' (fun ki => w ki.2) (repeatTests Unit H)
          (Layers.copies Unit (↥M.edgeSet) A) (vertical E univ) N s b η (20*z) M' D := by
  obtain ⟨idx,s,sp,lim,r⟩ := start_run t h ok tr up even room past ends mult
  exact ⟨idx,s,sp,lim,project r h.s.zp.le⟩

end
end MultiTotal.Projection
