import MultiMain.Extra
import MultiMain.RealData
import MultiMain.Paired
import MultiMain.VirtualReceivers
import MultiStages.HostChoice

/-! Obtain the two selections with an extra test on each paired side.
The initial class counts can be chosen before the exceptional sets.
The result applies to each of the original restricted factors. -/

namespace MultiTotal.Protect

open Finset Graph TotalColoring.Host TotalColoring.Split TotalColoring.Reserve
open scoped Classical
noncomputable section

def markedCost (τ : ℝ) := 6*(400/τ+4)

structure Ready (d N j p : ℕ) (θ θ₁ η β τ : ℝ) : Prop where
  scale : FeeScale d N θ θ₁ (θ*(4*share j)) β (1/2) (markedCost τ)
  trim : 2*((2^j:ℕ):ℝ)+1 ≤ (d:ℝ)/10
  budget : (24*η*d + 9*err d)/(θ*(4*share j)) ≤ (d:ℝ)/2
  positive : 0 < θ*(4*share j)
  upper : θ*(4*share j) ≤ 1
  en : 0 ≤ η
  es : η ≤ 1
  pos : 0 < τ
  bp : 0 < β
  hj : 2 ≤ j
  select : ∀ {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {Q : G.PadGraphs P N d} {X : K → Finset (G.PadVertex P N d)}
    (s : Setting G P Q X p θ₁ η), ∃ F f,
      (s.tests θ).Protected F f ∧ PairedFee P d η f ∧
      (s.tests θ).LayerChoices f (θ*(4*share j)) (markedCost τ)

theorem ready (N j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p) {θ θ₁ η β τ : ℝ}
    (tp : 0 < θ) (ts : θ ≤ 1) (up : 0 < θ₁) (us : θ₁ ≤ 1) (ep : 0 ≤ η)
    (tiny : 48*η < θ*(4*share j)) (bp : 0 < β) (pos : 0 < τ) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, Ready d N j p θ θ₁ η β τ := by
  have zp : 0 < θ*(4*share j) := by linarith only [tiny,ep]
  have zs : θ*(4*share j) ≤ 1 :=
    (mul_le_of_le_one_left (by unfold share; positivity) ts).trans
      (by linarith only [(share_small hj).2])
  have es : η ≤ 1 := by linarith only [tiny,zs]
  have ha : 6 ≤ markedCost τ := by
    unfold markedCost
    linarith [show (0:ℝ) ≤ 400/τ by positivity]
  obtain ⟨A,go⟩ := protect_extra N p hp tp ts up us zp zs bp (by norm_num : (0:ℝ)<1/2) _ ha
  obtain ⟨B,virt⟩ := virtual_scale j zp tiny
  refine ⟨max A B,?_⟩
  intro d hd
  obtain ⟨a,b⟩ := max_le_iff.mp hd
  obtain ⟨scale,choose⟩ := go d a
  obtain ⟨trim,budget⟩ := virt d b
  refine ⟨scale,trim,budget,zp,zs,ep,es,pos,bp,hj,?_⟩
  intro V E I K _ _ _ _ G P Q X s
  exact choose (s.tests θ) (PairedFee P d η) es
    (paired_test G P d s.geom scale.hd scale.cap ep es)

end
end MultiTotal.Protect
