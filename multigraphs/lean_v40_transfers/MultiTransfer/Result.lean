import MultiTransfer.Prices
import MultiTransfer.Ends
import MultiTransfer.Realize

/-! The transfer and average conclusions under explicit scalar,
test set and contact hypotheses. Every old live miss has its own
index. All conclusions hold for the same family of new named
matchings. -/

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
    {D : V → ℝ} {N η t l b a τ τ₁ κ ν θ z : ℝ}
    {m k q H w : ℕ} {W : Finset (Finset V)} {f : P → V → ℝ}
    {X : System C S w (τ₁/d) τ}

def Transfers (G : Graph V E) (R F : Finset E) (U : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (e : V → Option I)
    (u ρ g κ ν : ℝ) (W : Finset (Finset V)) (f : P → V → ℝ)
    (n : ℕ) {X : System C S w (τ₁/d) τ} (h : X.Screen) : Prop :=
  ∃ (T : Table (misses G U S) n) (x : Index (misses G U S) → Pick V n)
    (Y : C → Finset E),
    Mixed G R F U S A B e u ρ T ∧ (∀ i, 0 < T.law.atom i (x i)) ∧
    X.SeparatedPicks h x ∧ Swaps G R F U S A B u x Y d κ g ∧
    (∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)) ∧
    (∀ v, ((univ.filter fun c => v ∈ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)) ∧
    (Pairwise fun i j => Disjoint (ends S x i) (ends S x j)) ∧
    (∀ c, ∀ v ∈ ends S x c, ∀ y ∈ ends S x c, v ≠ y → y ∉ h.near v) ∧
    Light S x f ν ∧ ∀ v ∈ S, X.averageLoss h (ends S x) v ≤ τ

set_option maxHeartbeats 2000000 in
theorem transfers
    (p : ReserveData G R D A B S d N γ η u t l)
    (inputs : PathInputs G U R A B S u η d b)
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) (R ∪ F))
    (one : ∀ c, SingleLaw G R F (U c) A B e ε u)
    (many : ∀ c, Routed G R F (U c) S A B u (starts G (U c) S e) γ L g h d)
    (few : ∀ v, (startCount (misses G U S) v : ℝ) ≤ a)
    (each : ∀ c i, ((exceptional G U S e c i).card : ℝ) ≤ 2*g)
    (total : ∀ i, (∑ c, ((exceptional G U S e c i).card : ℝ)) ≤ κ*d/10)
    (screen : X.Screen)
    (cost : Prices d (Fintype.card C) (flowLength γ L h) g ε u b a γ τ (2048*g/L)
      κ ν (misses G U S) S W f m k q H θ z) :
    Transfers G R F U S A B e u (2048*g/(L*d)) g κ ν W f (flowLength γ L h) screen := by
  obtain ⟨T,law⟩ := mix one many
  have law' : Mixed G R F U S A B e u (2048*g/L/d) T := by rwa [div_div]
  obtain ⟨x,pos,safe,⟨watch,counts⟩,light,avg⟩ :=
    law'.select p inputs one few each total screen cost
  obtain ⟨Y,good⟩ := law.realize p inputs.matching dis avoid x pos
    (near := X.nearPair screen) safe counts
  refine ⟨T,x,Y,law,pos,safe,good,?_,?_,safe.unique_ends,safe.independent,light,avg⟩
  · intro c Z hz
    exact (Nat.cast_le.mpr (watch.sets c Z hz)).trans cost.scale
  · intro v
    have le : q ≤ (2*flowLength γ L h+1)*q := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (Nat.cast_le.mpr ((watch.colors v).trans le)).trans cost.scale

end
end MultiTotal.Walk
