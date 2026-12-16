import MultiSelected.Visits
import MultiSelected.Inputs
import MultiSelected.EndsRun
import MultiMoving.Result
import MultiSelected.AvoidChosen

/-! All transfer witnesses are retained when making the second
selection. The labels here use the predicted live misses. The named
switch still has to realize those predictions. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    {Z J : Type} [Fintype Z] [Fintype J]

open TotalColoring.Extraction

def Picked (G : Graph V E) (R : Finset E) (U : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (e : V → Option I)
    (u ρ g κ ν : ℝ) (W : Finset (Finset V)) (n : ℕ)
    {X : System C S m (τ₁/d) τ} (h : X.Screen)
    (H : SimpleGraph Z) [DecidableRel H.Adj] (O : Finset Z) (L : Finset (Finset Z))
    (j : Z ↪ V) (part : J → Finset V) (θ δ ε : ℝ) : Prop :=
  let f := First.Contacts.light H d θ O L j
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
    Light S x f ν ∧ (∀ v ∈ S, X.averageLoss h (ends S x) v ≤ τ) ∧
    ∃ (M : System.Transfers V C) (K : Trial V C m → Prop),
      M.used = used x ∧
      M.inserted = insertPairs G R ∅ u (extra A B (remain (actual G R u))) x ∧
      X.Pack M K ∧
      VisitCounts (partSites I part) (coreSites J A B) (coreSize J A B d) δ d K ∧
      (∀ i c, ((testsAt m c (endsIn (A i ∪ B i))).filter K).card ≤ ⌈width (A i) (B i) / d⌉₊) ∧
      let missed := predicted S (fun c y => y ∈ ends S x c) K
      (∀ v ∈ S, ∀ c, labelOf missed v = some c ↔ missed c v) ∧
      (∀ a b, (constraint H d θ O L).Adj a b → ∀ c,
        ¬(labelOf missed (j a) = some c ∧ labelOf missed (j b) = some c)) ∧
      (∀ c s, ∑ v ∈ S.filter (missed c), f s v ≤ 2*ν) ∧
      ∀ a (i : Bool), (((O.filter ((if i then H else constraint H d θ O L).Adj a)).filter
        fun b => labelOf missed (j b) = none).card : ℝ) < ε*d

end
end MultiTotal.Shortcut
