import MultiTransfer.Loads
import MultiTransfer.Support
import MultiTransfer.Select
import MultiTransfer.CoreTotal
import TotalColoring.FlowWatch

/-! A sufficient list of scalar tests for using the local lemma
simultaneously on the two distributions. The visit tests are
indexed by physical sets, without repetitions. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

open TotalColoring.Oriented

variable {P : Type} [Fintype P] [Fintype C] [DecidableEq C]

structure Prices (d r n : ℕ) (g ε u b a γ τ τ₂ κ ν : ℝ)
    (M : C → Finset V) (S : Finset V) (W : Finset (Finset V)) (f : P → V → ℝ)
    (m k q H : ℕ) (θ z : ℝ) : Prop where
  length : 0 < n
  half : d ≤ 2*r
  rd : r ≤ d
  gp : 0 ≤ g
  ep : 0 < ε
  bn : 0 ≤ b
  an : 0 ≤ a
  ht : 0 ≤ τ
  tn : 0 ≤ τ₂
  low : τ₂ ≤ 1/100
  small : 100*τ₂ ≤ κ
  big : 100 ≤ κ*d
  pairs : 2*(n:ℝ)*visitCost n g ε u b (100/(γ*d)) +
    n*insertionCost n r a ε u b (100/(γ*d)) ≤ 1/100
  threshold : 0 < q
  scale : (((2*n+1)*q : ℕ) : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)
  incidence : ∀ v, (W.filter fun Y => v ∈ Y).card ≤ H
  sets : ∀ c, ∀ Y ∈ W, 12 * (((M c ∩ Y).card : ℝ) +
    Y.card * visitCost n g ε u b (100/(γ*d))) ≤ q
  points : 12 * (a + r * visitCost n g ε u b (100/(γ*d))) ≤ q
  watch : ((2*n+1 : ℝ) * (H+1)) * (1/2 : ℝ)^q ≤ 1/128
  inc : (1/2:ℝ)^m * d ≤ 1/128
  guard : 32 * (3 * (d:ℝ) / 5 * τ₂) + 2 * m + 6 ≤ (d:ℝ) / 5 * τ
  pos : 0 < θ
  nn : ∀ s y, 0 ≤ f s y
  mass : ∀ s, ∑ y ∈ S, f s y ≤ z*d
  rows : ∀ y, ∑ s, f s y ≤ 1
  tiny : ∀ s y, f s y ≤ θ
  fee : (1/2:ℝ)^k * (1/θ) ≤ 1/128
  room : 32 * (z * τ₂ / θ) + 2*k + 6 ≤ ν / θ

variable {D : V → ℝ} {N η t l b a τ τ₁ τ₂ κ ν θ z : ℝ}
    {m k q H w : ℕ} {W : Finset (Finset V)} {f : P → V → ℝ}
    {X : System C S w (τ₁/d) τ}
    {T : Table (misses G U S) n}

set_option maxHeartbeats 1600000 in
theorem Mixed.select (law : Mixed G R F U S A B e u (τ₂/d) T)
    (p : ReserveData G R D A B S d N γ η u t l)
    (inputs : PathInputs G U R A B S u η d b)
    (one : ∀ c, SingleLaw G R F (U c) A B e ε u)
    (few : ∀ v, (startCount (misses G U S) v : ℝ) ≤ a)
    (each : ∀ c i, ((exceptional G U S e c i).card : ℝ) ≤ 2*g)
    (total : ∀ i, (∑ c, ((exceptional G U S e c i).card : ℝ)) ≤ κ*d/10)
    (screen : X.Screen)
    (cost : Prices d (Fintype.card C) n g ε u b a γ τ τ₂ κ ν (misses G U S) S W f m k q H θ z) :
    ∃ x, (∀ i, 0 < T.law.atom i (x i)) ∧ X.SeparatedPicks screen x ∧
      (WatchBound (misses G U S) x W q ∧ TerminalCounts A B d κ g x) ∧
      (Light S x f ν ∧ ∀ v ∈ S, X.averageLoss screen (ends S x) v ≤ τ) := by
  have vis := law.visits p inputs one cost.ep cost.bn cost.gp each
  have ins := law.inserts p inputs one cost.ep cost.bn few
  have watch := T.watch_counts W cost.length cost.threshold vis cost.incidence cost.sets
    (fun v => (mul_le_mul_of_nonneg_left (add_le_add (few v) le_rfl)
      (by norm_num : (0:ℝ) ≤ 12)).trans cost.points) cost.watch
  have cores := p.zones.terminal_counts (fun i => (p.pairs i).size) T law.columns
    cost.rd cost.tn cost.low cost.small cost.big (exceptional G U S e) each total
    (law.assigned p.zones)
  refine X.simultaneous_picks screen T cost.ht cost.half cost.rd cost.tn law.columns
    cost.length ?_ ?_ (law.clean p.zones) (law.off p.zones) vis ins cost.pairs cost.low
    cost.inc cost.guard f cost.pos cost.nn cost.mass cost.rows cost.tiny cost.fee cost.room
    watch cores
  · have := cost.gp
    have := cost.ep
    have := cost.bn
    have := p.scale.up
    have := p.scale.gp
    unfold visitCost
    positivity
  · have := cost.an
    have := cost.ep
    have := cost.bn
    have := p.scale.up
    have := p.scale.gp
    unfold insertionCost
    positivity

end
end MultiTotal.Walk
