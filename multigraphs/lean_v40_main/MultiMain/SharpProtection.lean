import MultiMain.SharpPadded
import MultiMain.Protection

/-! Initial boundary and complementary incidence estimates on the
same factors that are subsequently protected. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve
open scoped Classical
noncomputable section

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {d N j p : ℕ} [NeZero d] {θ θ₁ η β τ : ℝ} {P : Parts I V} {B : G.PadGraphs P N d}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i))
    (lab : G.PadVertex P N d → (G.padHost P B).EdgeType → PadClasses.Label τ)

def SharpBefore (j p : ℕ) (β θ θ₁ η : ℝ) : Prop :=
      ∃ prior : Prior (G.padHost P B) (G.padEmbed P N d) lab N d j β,
        (∀ i, ∀ x ∈ P.part i, ∀ b : Bool,
          |((((G.padHost P B).star (prior.reserve b) (.inl x)).filter (G.hostReal P B)).card : ℝ) -
            share j * (G.star (G.keptEdges P) x).card| ≤ 6 ∧
          |((((G.padHost P B).star (prior.reserve b) (.inl x)).filter
            (fun e => ¬ G.hostReal P B e)).card : ℝ) -
            share j * (((G.padHost P B).star univ (.inl x)).filter
              (fun e => ¬ G.hostReal P B e)).card| ≤ 6) ∧
        ∀ {K : Type} [Fintype K] (Y : K → Finset (G.PadVertex P N d)),
          (∀ k, (Y k).card ≤ d) → (∀ v, (univ.filter fun k => v ∈ Y k).card ≤ d^p) →
          (∀ k, ∀ v ∈ Y k, v ∉ (G.pruneLayout pads).short) →
          Modified pads prior Y θ θ₁ η

theorem sharp_before (r : Ready d N j p θ θ₁ η β τ) (geom : G.Geometry P N d θ₁ η)
    (reg : ∀ v, G.deg v = d) (mult : G.mu ≤ 2) (host : ∀ y, (G.padHost P B).deg y = d)
    (mu : (G.padHost P B).mu ≤ 2) {small : I → Prop}
    (ref : (G.hostClasses P B small).Refines τ d lab)
    (prior : Prior (G.padHost P B) (G.padEmbed P N d) lab N d j β)
    (sharp : ∀ i, ∀ x ∈ P.part i, ∀ b : Bool,
          |((((G.padHost P B).star (prior.reserve b) (.inl x)).filter (G.hostReal P B)).card : ℝ) -
            share j * (G.star (G.keptEdges P) x).card| ≤ 6 ∧
          |((((G.padHost P B).star (prior.reserve b) (.inl x)).filter
            (fun e => ¬ G.hostReal P B e)).card : ℝ) -
            share j * (((G.padHost P B).star univ (.inl x)).filter
              (fun e => ¬ G.hostReal P B e)).card| ≤ 6) :
    SharpBefore pads lab j p β θ θ₁ η := by
  refine ⟨prior,sharp,?_⟩
  intro K _ Y size load away
  exact Protect.modify pads prior r ⟨geom,reg,mult,host,size,load⟩ mu ref away

end

namespace Extraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def SharpHost (c : Cutoffs N n) (τ : ℝ) (j p : ℕ) (θ η : ℝ) : Prop :=
  letI : NeZero D := ⟨X.positive.ne'⟩
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    ∃ lab, (G.hostClasses P B (X.smallPart c)).Refines τ D lab ∧
      SharpBefore pads lab j p β θ c.θ η

end Extraction

theorem sharp_protection {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ)) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.SharpHost c (c.θ*(4*share j)) j p θ (3*rate N n) := by
  let τ := c.θ*(4*share j)
  have tp : 0 < τ := by unfold τ share; positivity
  have ep : 0 ≤ 3*rate N n := by unfold rate; positivity
  have es := virtual_small hN (by unfold share; positivity : 0 < θ*(4*share j)) reserve
  have us : c.θ ≤ 1 := by linarith only [c.spread,c.width]
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    prepare_factors hn (show 0 < N by omega) α pos c r a γ lam₀ gp rp scale small lam width cost
      hl tiny beta τ tp j hj
  obtain ⟨B,go⟩ := ready N j p hj hp ht ts up us ep es bp tp
  obtain ⟨S,choose⟩ := sharp_padded τ tp j N hj (by omega) β bp (by linarith only [bs])
  refine ⟨J,jmin,β,bp,bs,max A (max B (max 4 S)),?_⟩
  intro V E _ _ G _ D hd reg mult
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨large,more⟩ := max_le_iff.mp hb
  obtain ⟨four,ready⟩ := max_le_iff.mp more
  obtain ⟨X,concl,Q,pads,host,mu,gap,law,_⟩ := extract G D ha reg mult
  obtain ⟨lab,ref,prior,sharp⟩ := choose D ready G _ Q (X.smallPart c) pads host mu gap
  let _ : NeZero D := ⟨X.positive.ne'⟩
  refine ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,?_⟩
  exact sharp_before pads lab (go D large) (X.geometry c concl reg mult four le_rfl)
    reg mult host mu ref prior sharp

end
end MultiTotal.Graph
