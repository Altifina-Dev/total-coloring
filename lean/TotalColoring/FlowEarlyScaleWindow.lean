import TotalColoring.FlowEarlyScaleChoice

/-! Choose the host scale before the cover precision. Any later
increase of the precision works with the same transfer constants. -/

namespace TotalColoring.Host

structure EarlyWindow (γ t κ l z m e L s : ℝ) : Prop where
  height : 1 ≤ L
  large : 100 ≤ L+2
  room : 8 ≤ L*γ
  length : 2*m ≤ L
  slope : 5*l*(3+6/γ) ≤ γ*L
  sp : 0 < s
  ample : 128 < γ*s
  delta : 32/(γ*s) ≤ γ/100
  cap : L/s ≤ γ/1000
  zone : 5*(L/s) ≤ t
  assign : 16*(L/s) ≤ z
  small : 60*(L/s) ≤ z*γ
  tiny : 64*(L/s) ≤ κ*z
  live : 12*m*(L/s) ≤ e/4

variable {γ τ₁ τ t κ w ν l z m e : ℝ}

theorem EarlyChoice.window (h : EarlyChoice γ τ₁ τ t κ w ν l z m e) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ s₀ : ℝ, ∀ s ≥ s₀, EarlyWindow γ t κ l z m e L s := by
  let ρ := min (γ/1000) (min (t/5) (min (z/16)
    (min (z*γ/60) (min (κ*z/64) (e/(48*m))))))
  have gp := h.gp
  have fp := h.fp
  have zp := h.zp
  have kp := h.kp
  have ep := h.ep
  have mp := h.mp
  have rp : 0 < ρ := by unfold ρ; positivity
  refine ⟨max 100 (max (8/γ) (max (2*m) (5*l*(3+6/γ)/γ))), ?_⟩
  intro L hl
  obtain ⟨large, tail⟩ := max_le_iff.mp hl
  obtain ⟨room, rest⟩ := max_le_iff.mp tail
  obtain ⟨length, slope⟩ := max_le_iff.mp rest
  have lp : 0 < L := by linarith only [large]
  refine ⟨max (L/ρ) (3200/γ/γ), ?_⟩
  intro s hs
  obtain ⟨low, high⟩ := max_le_iff.mp hs
  have sp := (div_pos lp rp).trans_le low
  have paid : L/s ≤ ρ := by
    rw [div_le_iff₀ sp, mul_comm]
    exact (div_le_iff₀ rp).mp low
  have wide : 3200/γ ≤ γ*s := by rw [mul_comm]; exact (div_le_iff₀ gp).mp high
  have amt : 3200 ≤ γ*s := by
    refine le_trans ?_ wide
    exact (le_div_iff₀ gp).mpr (by linarith only [h.gl])
  obtain ⟨cap, a⟩ := le_min_iff.mp paid
  obtain ⟨zone, b⟩ := le_min_iff.mp a
  obtain ⟨assign, c⟩ := le_min_iff.mp b
  obtain ⟨small, f⟩ := le_min_iff.mp c
  obtain ⟨tiny, live⟩ := le_min_iff.mp f
  refine ⟨by linarith only [large], by linarith only [large], (div_le_iff₀ gp).mp room,
    length, ?_, sp, by linarith only [amt], ?_, cap, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm γ]
    exact (div_le_iff₀ gp).mp slope
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_le_iff₀ gp).mp wide]
  · linarith only [zone]
  · linarith only [assign]
  · linarith only [small]
  · linarith only [tiny]
  · rw [le_div_iff₀ (by positivity)] at live
    linarith only [live]

end TotalColoring.Host
