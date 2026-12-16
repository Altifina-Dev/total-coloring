import MultiStages.LayerChoice
import MultiStages.Combine
import MultiStages.FirstData
import MultiStages.BasicTests
import MultiStages.Neighborhood
import MultiStages.Weighted

/-! Extension of MultiStages.FirstChoice with one additional family of
small-support tests for bipartite sides. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

theorem first_choice_extra (N p : ℕ) (hp : 1 ≤ p) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      ∀ {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
        [Fintype B] [Fintype K] {G : Graph V E} {θ θ₁ η : ℝ}
        (D : FirstData G I J B K d N p θ θ₁ η) (Q : (V → ℕ) → Prop),
      Testable G D.S d 2 (6*((N:ℝ)+2)) Q →
      0 ≤ θ → θ ≤ 1 → 0 ≤ θ₁ → θ₁ ≤ 1 → η ≤ 1 →
      2 ≤ d → 6 ≤ (Real.log d)^2 → (N+2)*d ≤ d^2 →
      err d ≤ d → err d ≤ θ*d → err d ≤ θ₁*d →
      ∃ F : Finset E, ∃ f : V → ℕ, D.Protected F f ∧ Q f := by
  let C := 6*((N:ℝ)+2)
  have hc : 12 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨D₀,go⟩ := simultaneous_fees (max (combinedPower p) 2 + 1) C (by linarith)
  refine ⟨D₀,?_⟩
  intro d large V E I J B K _ _ _ _ _ _ G θ θ₁ η D Q more tp ts up us es hd logs cap he low core
  have a := testable_singletons (C := C) hd D.reg D.sep logs
  have b := testable_low D.low hd D.sep hc tp ts low D.low_size D.low_load D.away D.few
  have c := testable_undersized D.under hd D.sep hc up us core D.under_size D.under_load
    D.inside D.boundary
  have r := testable_padding D.pad D.small hd D.reg D.sep (C := C) (N := N) le_rfl he es
    D.dis D.compat D.pad_size cap D.pad_cut
  have e := testable_exceptional D.X hd D.reg D.sep hp (C := C) (by linarith) D.x_size D.x_load
  have w := testable_weighted D.high D.reg D.sep hd D.size D.out D.cut (C := C) (by linarith)
  have all := a.combine (b.combine (c.combine (r.combine (e.combine w hd) hd) hd) hd) hd
  obtain ⟨F,f,⟨⟨single,lo,under,pad,exc,weighted⟩,extra⟩,quota,charge,names⟩ :=
    go d large G D.S _ D.reg D.mu D.big D.sep D.size (all.combine more hd)
  exact ⟨F,f,⟨quota,charge,names,single,lo,under,pad,exc,weighted⟩,extra⟩

theorem protect_extra (N p : ℕ) (hp : 1 ≤ p) {θ θ₁ z β γ : ℝ}
    (tp : 0 < θ) (ts : θ ≤ 1) (up : 0 < θ₁) (us : θ₁ ≤ 1)
    (zp : 0 < z) (zs : z ≤ 1) (bp : 0 < β) (gp : 0 < γ) (a : ℝ) (ha : 6 ≤ a) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, FeeScale d N θ θ₁ z β γ a ∧
      ∀ {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
        [Fintype B] [Fintype K] {G : Graph V E} {η : ℝ}
        (D : FirstData G I J B K d N p θ θ₁ η) (Q : (V → ℕ) → Prop), η ≤ 1 →
        Testable G D.S d 2 (6*((N:ℝ)+2)) Q →
        ∃ F : Finset E, ∃ f : V → ℕ, D.Protected F f ∧ Q f ∧ D.LayerChoices f z a := by
  obtain ⟨D₁,scale⟩ := fee_scale N tp up zp bp gp a ha
  obtain ⟨D₂,first⟩ := first_choice_extra N p hp
  obtain ⟨D₃,second⟩ := replace_groups a ha z zp zs
  refine ⟨max D₁ (max D₂ D₃),?_⟩
  intro d hd
  obtain ⟨lo,hi⟩ := max_le_iff.mp hd
  obtain ⟨l,r⟩ := max_le_iff.mp hi
  have large := scale d lo
  refine ⟨large,?_⟩
  intro V E I J B K _ _ _ _ _ _ G η D Q es more
  obtain ⟨F,f,fd,extra⟩ := first d l D Q more tp.le ts up.le us es large.hd large.logs large.cap
    large.he large.low large.core
  refine ⟨F,f,fd,extra,?_⟩
  intro U T _ _ ι M W R Y reg dis charge link supply
  have single := feeAt_single ι f fd.single
  obtain ⟨A,moves,arrive,bud⟩ := second d r large.room M W R Y
    (D.high.map ι) (D.receivers.map ι) (feeAt ι f) (fun i => (D.S i).map ι) η
    reg dis (D.high_sep ι) es (D.targets ι) (D.part_sep ι)
    (fun i => by rw [card_map]; exact D.size i) charge single supply
    (D.largeWeighted ι f fd M link)
  exact ⟨A,moves,charge,single,arrive,bud⟩

end
end MultiTotal.Protect
