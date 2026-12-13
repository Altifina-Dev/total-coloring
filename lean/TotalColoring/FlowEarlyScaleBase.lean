import TotalColoring.FlowEarlyScaleWindow
import TotalColoring.ReturnSettings

/-! Choose the extraction tolerance before the density gap is known.
After extraction any positive gap gives a positive cut allowance b. -/

namespace TotalColoring.Host

structure EarlyScale (γ τ₁ τ t κ w ν l z m e L s ε : ℝ) : Prop
    extends EarlyChoice γ τ₁ τ t κ w ν l z m e, EarlyWindow γ t κ l z m e L s where
  positive : 0 < ε
  ew : ε ≤ w
  low : 2*ε ≤ L/s
  few : 3*ε ≤ 1/100
  fine : 2*ε ≤ 100*w
  mix : ε ≤ e/4

variable {γ τ₁ τ t κ w ν l z m e L s ε β : ℝ}

theorem early_scale (gp : 0 < γ) (gl : γ ≤ 1) (p₁ : 0 < τ₁)
    (tp : 0 < τ) (tl : τ ≤ 1) (fp : 0 < t) (fl : t ≤ 1) (kp : 0 < κ)
    (wp : 0 < w) (np : 0 < ν) :
    ∃ l z m e L₀ : ℝ, ∀ L ≥ L₀, ∃ s₀ : ℝ, ∀ s ≥ s₀,
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        EarlyScale γ τ₁ τ t κ w ν l z m e L s ε := by
  obtain ⟨l,z,m,e,h⟩ := early_choice gp gl p₁ tp tl fp fl kp wp np
  obtain ⟨L₀,large⟩ := h.window
  refine ⟨l,z,m,e,L₀,?_⟩
  intro L hL
  obtain ⟨s₀,choice⟩ := large L hL
  refine ⟨s₀,?_⟩
  intro s hs
  have g := choice s hs
  have ep := h.ep
  have lp := zero_lt_one.trans_le g.height
  have sp := g.sp
  refine ⟨min w (min (L/s/2) (min (1/300) (e/4))), by positivity, ?_⟩
  intro ε pos he
  obtain ⟨ew,rest⟩ := le_min_iff.mp he
  obtain ⟨low,last⟩ := le_min_iff.mp rest
  obtain ⟨few,mix⟩ := le_min_iff.mp last
  exact ⟨h,g,pos,ew,by linarith only [low],by linarith only [few],
    by linarith only [ew, wp],mix⟩

namespace EarlyScale

variable (h : EarlyScale γ τ₁ τ t κ w ν l z m e L s ε)

include h

theorem zone_four : 4*(L/s) ≤ t := by linarith only [h.zone,h.fp]

theorem settings (bp : 0 < β) : ∃ b : ℝ, Settings L γ s ε β m e b l z := by
  let b := min (m/3) (min (e/32) (β*e/100))
  have ep := h.ep
  have mp := h.mp
  have positive : 0 < b := by unfold b; positivity
  have order : b ≤ m/3 := min_le_left _ _
  have ext : b ≤ e/32 := (min_le_right _ _).trans (min_le_left _ _)
  have gap : b ≤ β*e/100 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,h.height,h.gp,h.gl,h.sp,h.ample,?_,h.assign,h.width,h.wide,h.slope,h.error,
    h.exception,positive,?_,h.length,?_,?_,h.mix,?_,bp⟩
  · linarith only [h.cap,h.gl]
  · linarith only [order,mp]
  · linarith only [h.live,ext,ep]
  · linarith only [ext]
  · linarith only [gap,positive]

end EarlyScale
end TotalColoring.Host
