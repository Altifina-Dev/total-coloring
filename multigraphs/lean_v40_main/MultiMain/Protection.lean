import MultiMain.GeometryExtraction
import MultiMain.Apply

/-! A common threshold for extraction, the split, protection and
restoration. The incidence exponent p is fixed before the threshold.
The exceptional family can be chosen after the split is known. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve
open scoped Classical
noncomputable section

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {d N j p : ℕ} [NeZero d] {θ θ₁ η β τ : ℝ} {P : Parts I V} {B : G.PadGraphs P N d}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i))
    (lab : G.PadVertex P N d → (G.padHost P B).EdgeType → PadClasses.Label τ)

def BeforeTests (j p : ℕ) (β θ θ₁ η : ℝ) : Prop :=
      ∃ prior : Prior (G.padHost P B) (G.padEmbed P N d) lab N d j β,
        ∀ {K : Type} [Fintype K] (Y : K → Finset (G.PadVertex P N d)),
          (∀ k, (Y k).card ≤ d) → (∀ v, (univ.filter fun k => v ∈ Y k).card ≤ d^p) →
          (∀ k, ∀ v ∈ Y k, v ∉ (G.pruneLayout pads).short) →
          Modified pads prior Y θ θ₁ η

theorem before_tests (r : Ready d N j p θ θ₁ η β τ) (geom : G.Geometry P N d θ₁ η)
    (reg : ∀ v, G.deg v = d) (mult : G.mu ≤ 2) (host : ∀ y, (G.padHost P B).deg y = d)
    (mu : (G.padHost P B).mu ≤ 2) {small : I → Prop}
    (ref : (G.hostClasses P B small).Refines τ d lab)
    (split : (G.padHost P B).PadSplit (G.padEmbed P N d) lab N d j β) :
    BeforeTests pads lab j p β θ θ₁ η := by
  obtain ⟨prior⟩ := Prior.of_split split
  refine ⟨prior,?_⟩
  intro K _ Y size load away
  exact Protect.modify pads prior r ⟨geom,reg,mult,host,size,load⟩ mu ref away

end

namespace Extraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def ProtectedHost (c : Cutoffs N n) (τ : ℝ) (j p : ℕ) (θ η : ℝ) : Prop :=
  letI : NeZero D := ⟨X.positive.ne'⟩
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    ∃ lab, (G.hostClasses P B (X.smallPart c)).Refines τ D lab ∧
      BeforeTests pads lab j p β θ c.θ η

end Extraction

theorem lemma_7_6 {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (ht : 0 < θ) (tiny : 100 * r ≤ θ ^ 3 / 100)
    (beta : r ^ 2 ≤ θ) (τ : ℝ) (tp : 0 < τ) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (η : ℝ) (price : 3 * rate N n ≤ η) (ep : 0 ≤ η) (es : 48*η < θ*(4*share j))
    (ts : θ ≤ 1) (up : 0 < c.θ) (us : c.θ ≤ 1) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c θ ∧ X.ProtectedHost c τ j p θ η := by
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    prepare_factors hn hN α pos c r a γ θ gp rp scale small lam width cost ht tiny beta τ tp j hj
  obtain ⟨B,go⟩ := ready N j p hj hp ht ts up us ep es bp tp
  refine ⟨J,jmin,β,bp,bs,max A (max B 4),?_⟩
  intro V E _ _ G _ D hd reg mult
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨large,four⟩ := max_le_iff.mp hb
  obtain ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,split⟩ := extract G D ha reg mult
  let _ : NeZero D := ⟨X.positive.ne'⟩
  refine ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,?_⟩
  apply before_tests pads lab (go D large) (X.geometry c concl reg mult four price)
    reg mult host mu ref
  convert split using 1

end
end MultiTotal.Graph
