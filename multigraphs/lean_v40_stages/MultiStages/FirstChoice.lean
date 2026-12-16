import MultiStages.Combine
import MultiStages.FirstData
import MultiStages.BasicTests
import MultiStages.Neighborhood
import MultiStages.Weighted

/-! All the tests in the first step of Lemma 7.6 hold for the same
protected edge set. The high-vertex test uses the same charges as the
singleton and neighborhood tests, including any repeated choices. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

def combinedPower (p : ℕ) :=
  max 1 (max 1 (max 1 (max 2 (max p 2 + 1) + 1) + 1) + 1) + 1

theorem first_choice (N p : ℕ) (hp : 1 ≤ p) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      ∀ {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
        [Fintype B] [Fintype K] {G : Graph V E} {θ θ₁ η : ℝ}
        (D : FirstData G I J B K d N p θ θ₁ η),
      0 ≤ θ → θ ≤ 1 → 0 ≤ θ₁ → θ₁ ≤ 1 → η ≤ 1 →
      2 ≤ d → 6 ≤ (Real.log d)^2 → (N+2)*d ≤ d^2 →
      err d ≤ d → err d ≤ θ*d → err d ≤ θ₁*d →
      ∃ F : Finset E, ∃ f : V → ℕ, D.Protected F f := by
  let C := 6*((N:ℝ)+2)
  have hc : 12 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨D₀,go⟩ := simultaneous_fees (combinedPower p) C (by linarith)
  refine ⟨D₀,?_⟩
  intro d large V E I J B K _ _ _ _ _ _ G θ θ₁ η D tp ts up us es hd logs cap he low core
  have a := testable_singletons (C := C) hd D.reg D.sep logs
  have b := testable_low D.low hd D.sep hc tp ts low D.low_size D.low_load D.away D.few
  have c := testable_undersized D.under hd D.sep hc up us core D.under_size D.under_load
    D.inside D.boundary
  have r := testable_padding D.pad D.small hd D.reg D.sep (C := C) (N := N) le_rfl he es
    D.dis D.compat D.pad_size cap D.pad_cut
  have e := testable_exceptional D.X hd D.reg D.sep hp (C := C) (by linarith) D.x_size D.x_load
  have w := testable_weighted D.high D.reg D.sep hd D.size D.out D.cut (C := C) (by linarith)
  have all := a.combine (b.combine (c.combine (r.combine (e.combine w hd) hd) hd) hd) hd
  obtain ⟨F,f,⟨single,lo,under,pad,exc,weighted⟩,quota,charge,names⟩ :=
    go d large G D.S _ D.reg D.mu D.big D.sep D.size all
  exact ⟨F,f,quota,charge,names,single,lo,under,pad,exc,weighted⟩

end
end MultiTotal.Protect
