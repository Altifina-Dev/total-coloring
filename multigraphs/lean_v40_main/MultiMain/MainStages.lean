import MultiMain.HostStages

/-! A uniform degree threshold for extraction, protection, the entire
stage procedure and the projection of all early matchings. The prior
split is chosen before both the tests and the number of early colors. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve
open scoped Classical
noncomputable section

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {d N j p : ℕ} [NeZero d] {θ θ₁ η β τ : ℝ} {P : Parts I V} {B : G.PadGraphs P N d}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i))
    (lab : G.PadVertex P N d → (G.padHost P B).EdgeType → PadClasses.Label τ)

def EarlyBefore (j p : ℕ) (β θ θ₁ η : ℝ) : Prop :=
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
          ∀ r s : ℕ, 4*share j*d ≤ s → r + s = d + 2 → r ≤ d →
            EarlyHost pads prior Y θ θ₁ η r

end

namespace Extraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def StageHost (c : Cutoffs N n) (τ : ℝ) (j p : ℕ) (θ η : ℝ) : Prop :=
  letI : NeZero D := ⟨X.positive.ne'⟩
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    ∃ lab, (G.hostClasses P B (X.smallPart c)).Refines τ D lab ∧
      EarlyBefore pads lab j p β θ c.θ η

end Extraction

theorem early_matchings {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1)
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ)) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.StageHost c (c.θ*(4*share j)) j p θ (3*rate N n) := by
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    sharp_protection hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
      j p hj hp ht ts up reserve
  have g : 0 < 4*share j := by unfold share; positivity
  obtain ⟨B,go⟩ := Stage.schedule N (p+3+3) (by omega) θ (4*share j) β ht g upper area bp
    (by linarith only [bs])
  obtain ⟨C,pad⟩ := eventually_ready (L := N) (by exact_mod_cast (show 1 ≤ N by omega))
  refine ⟨J,jmin,β,bp,bs,max A (max B (max C 4)),?_⟩
  intro V E _ _ G _ D hd reg mult
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨large,more⟩ := max_le_iff.mp hb
  obtain ⟨ready,four⟩ := max_le_iff.mp more
  obtain ⟨u,sch⟩ := go D large
  obtain ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,prior,sharp,modif⟩ := extract G D ha reg mult
  let _ : NeZero D := ⟨X.positive.ne'⟩
  have bounds := X.later.host_bounds (X.later.tests c) X.bound X.positive X.first
    (by linarith only [width,c.width]) small (small_rate c) (initial_small c)
    (fun z _ => (X.later.threshold c (X.later.few c) z).2)
  have geom := X.geometry c concl reg mult four (η := 3 * rate N n) le_rfl
  have es : 3 * rate N n ≤ 1 := by linarith only [cost,width,c.width]
  refine ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,prior,sharp,?_⟩
  intro K _ Y size few away e s late split ed
  exact run_host pads prior (modif Y size few away) sch ht late split ed (by omega)
    (pad D ready) bounds geom es reg host mu size few

end
end MultiTotal.Graph
