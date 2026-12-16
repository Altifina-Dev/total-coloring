import MultiBalance.Combined
import MultiMain.PaperStages

/-! A common choice in Theorems 5.1 through 5.3. All constants
precede the graph, and the coloring of the early union can respond
to arbitrary admissible weights supplied after that union is fixed. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve
open scoped Classical
noncomputable section

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {d N j p : ℕ} [NeZero d] {θ θ₁ η β τ : ℝ} {P : Parts I V} {B : G.PadGraphs P N d}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i))
    (lab : G.PadVertex P N d → (G.padHost P B).EdgeType → PadClasses.Label τ)

def BalanceBefore (j p : ℕ) (β θ η : ℝ) : Prop :=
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
          ∀ r s : ℕ, 4*share j*d ≤ s → r + s = d + 2 → r ≤ d → d ≤ 2*r →
            ∃ (F : Finset E) (R : Finset (G.padHost P B).EdgeType),
              FirstProperty G P B F (prior.reserve false) R j prior.k (θ*(4*share j)) ∧
              Stage.BalancedEarly G P B (G.liftNames P B F) R Y r (4*share j) η

end

namespace Extraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def BalanceHost (c : Cutoffs N n) (τ : ℝ) (j p : ℕ) (θ η : ℝ) : Prop :=
  letI : NeZero D := ⟨X.positive.ne'⟩
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    ∃ lab, (G.hostClasses P B (X.smallPart c)).Refines τ D lab ∧
      BalanceBefore pads lab j p β θ η

end Extraction

theorem theorem_5_3 {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1)
    (thin : 4*θ+13*c.θ < 1/(N:ℝ))
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ)) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.BalanceHost c (c.θ*(4*share j)) j p θ (3*rate N n) := by
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    theorem_5_2 hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
      j p hj hp ht ts up area upper thin reserve
  have g : 0 < 4*share j := by unfold share; positivity
  have np : 0 < N := by omega
  have tiny' : 20 * (3 * rate N n) < 1 / 4 := by linarith only [cost,scale,small]
  obtain ⟨B,large⟩ := Stage.balance_scale N (4*share j) tiny'
  obtain ⟨C,pad⟩ := eventually_ready (L := N) (by exact_mod_cast (show 1 ≤ N by omega))
  refine ⟨J,jmin,β,bp,bs,max A (max B C),?_⟩
  intro V E _ _ G _ D hd reg mult
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨high,ready⟩ := max_le_iff.mp hb
  obtain ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,prior,sharp,early⟩ := extract G D ha reg mult
  let _ : NeZero D := ⟨X.positive.ne'⟩
  have bounds := X.later.host_bounds (X.later.tests c) X.bound X.positive X.first
    (by linarith only [width,c.width]) small (small_rate c) (initial_small c)
    (fun z _ => (X.later.threshold c (X.later.few c) z).2)
  refine ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,prior,sharp,?_⟩
  intro K _ Y size few away e s late split ed half
  obtain ⟨F,R,first,colors⟩ := early Y size few away e s late split ed
  exact ⟨F,R,first,Stage.balance_early G _ Q (pad D ready) bounds reg host pads np g half
    (large D high) colors⟩

end
end MultiTotal.Graph
