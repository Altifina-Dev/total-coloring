import MultiMoving.Prices
import MultiMoving.Parity
import MultiMoving.Single
import MultiTransfer.Ends
import MultiMoving.Realize

/-! The transfer and average conclusions under explicit scalar,
test set and contact hypotheses. Every old live miss has its own
index. All conclusions hold for the same family of new named
matchings. -/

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
    {μ : ℕ} {L₀ : ℝ} {D : V → ℝ} {N η t l b a τ τ₁ κ ν θ z : ℝ}
    {m k q H w : ℕ} {W : Finset (Finset V)} {f : P → V → ℝ}
    {X : System C S w (τ₁/d) τ}

def Transfers (G : Graph V E) (R : Finset E) (U : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (e : V → Option I)
    (u ρ g κ ν : ℝ) (W : Finset (Finset V)) (f : P → V → ℝ)
    (n : ℕ) {X : System C S w (τ₁/d) τ} (h : X.Screen) : Prop :=
  ∃ (T : Table (misses G U S) n) (x : Index (misses G U S) → Pick V n)
    (Y : C → Finset E),
    Shortcut.Mixed G R U S A B e u ρ T ∧ (∀ i, 0 < T.law.atom i (x i)) ∧
    X.SeparatedPicks h x ∧ Shortcut.Swaps G R U S A B u x Y d κ g ∧
    TerminalCounts A B d κ g x ∧
    (∀ i, B i = ∅ → ∀ c, (terminals x (A i ∪ B i) c).card = 0 →
      ((A i).filter fun v => (G.star (Y c) v).Nonempty).card % 2 =
        ((A i).filter fun v => (G.star (U c) v).Nonempty).card % 2) ∧
    (∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)) ∧
    (∀ v, ((univ.filter fun c => v ∈ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)) ∧
    (Pairwise fun i j => Disjoint (ends S x i) (ends S x j)) ∧
    (∀ c, ∀ v ∈ ends S x c, ∀ y ∈ ends S x c, v ≠ y → y ∉ h.near v) ∧
    Light S x f ν ∧ ∀ v ∈ S, X.averageLoss h (ends S x) v ≤ τ

set_option maxHeartbeats 2000000 in
theorem transfers
    (p : Data G R A B S d γ u L₀ μ)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (laws : ∀ c, MatchingLaw G (U c) A B S (Shortcut.error d γ L₀ μ))
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) R)
    (one : ∀ c, SingleLaw G R ∅ (U c) A B e ε u)
    (many : ∀ c, Shortcut.Routed G R (U c) S A B u (starts G (U c) S e) (γ/μ) L g h d)
    (few : ∀ v, (startCount (misses G U S) v : ℝ) ≤ a)
    (each : ∀ c i, ((exceptional G U S e c i).card : ℝ) ≤ 2*g)
    (total : ∀ i, (∑ c, ((exceptional G U S e c i).card : ℝ)) ≤ κ*(1/(10*(μ:ℝ)))*d)
    (big : 20 ≤ κ*(8*(1/(10*(μ:ℝ)))*d))
    (screen : X.Screen)
    (cost : Prices d (Fintype.card C) (Walk.flowLength (γ/μ) L h) g ε u b a (γ/μ) τ (2048*g/L)
      κ ν (misses G U S) S W f m k q H θ z) :
    Shortcut.Transfers G R U S A B e u (2048*g/(L*d)) g κ ν W f (Walk.flowLength (γ/μ) L h) screen := by
  obtain ⟨T,law⟩ := Shortcut.mix one many
  have law' : Shortcut.Mixed G R U S A B e u (2048*g/L/d) T := by rwa [div_div]
  obtain ⟨x,pos,safe,⟨watch,counts⟩,light,avg⟩ :=
    law'.select p inputs laws one few each total big screen cost
  obtain ⟨Y,good⟩ := law.realize p inputs.matching dis avoid x pos
    (near := X.nearPair screen) safe counts
  refine ⟨T,x,Y,law,pos,safe,good,counts,?_,?_,?_,safe.unique_ends,safe.independent,light,avg⟩
  · intro i ord c empty
    rw [good.names]
    exact law.parity p x pos good.simple (near := X.nearPair screen) safe good.data i ord c empty
  · intro c Z hz
    exact (Nat.cast_le.mpr (watch.sets c Z hz)).trans cost.scale
  · intro v
    have le : q ≤ (2*Walk.flowLength (γ/μ) L h+1)*q := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (Nat.cast_le.mpr ((watch.colors v).trans le)).trans cost.scale

end
end MultiTotal.Shortcut
