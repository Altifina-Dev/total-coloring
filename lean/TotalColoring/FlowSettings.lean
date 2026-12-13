import TotalColoring.FlowPrepared
import TotalColoring.FlowAllowances

/-! Uniform parameters for the exterior coloring and tight placement.
The sequence of type tolerances is chosen after L and s. -/

namespace TotalColoring

open Host Flow Tight

structure ExteriorSettings (a : CoreAllowances) (w L s ε : ℝ) : Prop where
  wp : 0 < w
  step : 160*w ≤ a.μ
  height : 1 ≤ L
  large : 100 ≤ L+2
  sp : 0 < s
  ep : 0 < ε
  fit : 8*ε ≤ a.μ
  fine : 2*ε ≤ 100*w
  tiny : ε ≤ w^2
  placement : ∃ D : ℕ, ∀ d ≥ D, PlacementScale d (pairCap+6) a.μ (a.μ/4) w
  paint : ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
    (∀ i, 3 ≤ i → α i * (L+2) ≤ L/s) → PaintSupply a.μ w L ε α

theorem exterior_settings {a : CoreAllowances} (allow : PlacementAllowances a) :
    ∃ w L s ε : ℝ, ExteriorSettings a w L s ε := by
  let ν := a.μ/80
  have ap := a.positive
  have np : 0 < ν := by unfold ν; positivity
  have nl : ν ≤ 1 := by unfold ν; linarith only [allow.cap]
  obtain ⟨A,ap',placement⟩ := allow.threshold
  obtain ⟨B,bp,tail⟩ := tail_small np nl
  obtain ⟨C,cp,palette⟩ := palette_scale np nl
  let w := min A (min B C)
  have wp : 0 < w := lt_min ap' (lt_min bp cp)
  obtain ⟨step,place⟩ := placement w wp (min_le_left _ _)
  have contact := tail w wp ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨γ,j,gp,gl,hj,eq,D,colors⟩ :=
    palette w wp ((min_le_right _ _).trans (min_le_right _ _))
  let δ := γ/10000
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨τ₁,τ,t,pc⟩ := path_constants contact dp
  have tl : τ ≤ 1 := by linarith only [pc.row,pc.step]
  obtain ⟨l,z,m,e,L₀,get⟩ :=
    early_scale gp gl pc.step pc.tp tl pc.stop pc.cap dp wp np
  obtain ⟨s₀,choose⟩ := get L₀ le_rfl
  obtain ⟨ε₀,ep,select⟩ := choose s₀ le_rfl
  let ε := min ε₀ (min (w^2) (a.μ/8))
  have pos : 0 < ε := by unfold ε; positivity
  have fit : ε ≤ a.μ/8 := (min_le_right _ _).trans (min_le_right _ _)
  have tiny : ε ≤ w^2 := (min_le_right _ _).trans (min_le_left _ _)
  have h := select ε pos (min_le_left _ _)
  refine ⟨w,L₀,s₀,ε,wp,step,h.height,h.large,h.sp,pos,by linarith only [fit],
    h.fine,tiny,place,?_⟩
  intro α positive small
  exact h.supply pc ⟨D,colors⟩ hj eq (by unfold δ; linarith only [gp])
    positive small (by linarith only [allow.cap]) (by unfold ν; linarith only [ap])

end TotalColoring
