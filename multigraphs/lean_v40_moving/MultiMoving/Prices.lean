import MultiMoving.Loads
import MultiMoving.Support
import MultiMoving.Core
import MultiTransfer.Prices
import TotalColoring.FlowWatch

/-! A sufficient list of scalar tests for using the local lemma
simultaneously on the two distributions. The visit tests are
indexed by physical sets, without repetitions. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

open TotalColoring.Oriented

variable {P : Type} [Fintype P] [Fintype C] [DecidableEq C]

variable {μ : ℕ} {D : V → ℝ} {N η t l b a τ τ₁ τ₂ κ ν θ z : ℝ}
    {m k q H w : ℕ} {W : Finset (Finset V)} {f : P → V → ℝ}
    {X : System C S w (τ₁/d) τ}
    {T : Table (misses G U S) n}

set_option maxHeartbeats 1600000 in
theorem Mixed.select (law : Shortcut.Mixed G R U S A B e u (τ₂/d) T)
    (p : Data G R A B S d γ u L μ)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (laws : ∀ c, MatchingLaw G (U c) A B S (Shortcut.error d γ L μ))
    (one : ∀ c, SingleLaw G R ∅ (U c) A B e ε u)
    (few : ∀ v, (startCount (misses G U S) v : ℝ) ≤ a)
    (each : ∀ c i, ((exceptional G U S e c i).card : ℝ) ≤ 2*g)
    (total : ∀ i, (∑ c, ((exceptional G U S e c i).card : ℝ)) ≤ κ*(1/(10*(μ:ℝ)))*d)
    (big : 20 ≤ κ*(8*(1/(10*(μ:ℝ)))*d))
    (screen : X.Screen)
    (cost : Prices d (Fintype.card C) n g ε u b a (γ/μ) τ τ₂ κ ν (misses G U S) S W f m k q H θ z) :
    ∃ x, (∀ i, 0 < T.law.atom i (x i)) ∧ X.SeparatedPicks screen x ∧
      (WatchBound (misses G U S) x W q ∧ TerminalCounts A B d κ g x) ∧
      (Light S x f ν ∧ ∀ v ∈ S, X.averageLoss screen (ends S x) v ≤ τ) := by
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr p.mp
  have dp := p.dp
  have gp := p.gp
  have eq : 100*(μ:ℝ)/(γ*d) = 100/((γ/μ)*d) := by field_simp
  have vis := law.visits p inputs laws one cost.ep cost.bn cost.gp each
  have ins := law.inserts p inputs laws one cost.ep cost.bn few
  rw [eq] at vis ins
  have watch := T.watch_counts W cost.length cost.threshold vis cost.incidence cost.sets
    (fun v => (mul_le_mul_of_nonneg_left (add_le_add (few v) le_rfl)
      (by norm_num : (0:ℝ) ≤ 12)).trans cost.points) cost.watch
  have cores := terminal_counts p.zones (by positivity) p.size T law.columns
    cost.rd cost.tn cost.low cost.small big (exceptional G U S e) each total
    (law.assigned p.zones)
  refine X.simultaneous_picks screen T cost.ht cost.half cost.rd cost.tn law.columns
    cost.length ?_ ?_ (law.clean p.zones) (law.off p.zones) vis ins cost.pairs cost.low
    cost.inc cost.guard f cost.pos cost.nn cost.mass cost.rows cost.tiny cost.fee cost.room
    watch cores
  · have := cost.gp
    have := cost.ep
    have := cost.bn
    have := p.up
    have := p.gp
    unfold visitCost
    positivity
  · have := cost.an
    have := cost.ep
    have := cost.bn
    have := p.up
    have := p.gp
    unfold insertionCost
    positivity

end
end MultiTotal.Shortcut
