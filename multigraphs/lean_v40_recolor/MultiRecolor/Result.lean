import MultiRecolor.Names
import MultiSelected.Picked

/-! Theorem 5.5 on the active graph. The labels are defined by
the actual missing colors of the new named matchings. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    {Z J : Type} [Fintype Z] [Fintype J]

open TotalColoring.Extraction

structure Painted (G : Graph V E) (R F : Finset E) (U Y Y' : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (u : ℝ)
    (H : SimpleGraph Z) [DecidableRel H.Adj] (O : Finset Z) (L : Finset (Finset Z))
    (j : Z ↪ V) (part : J → Finset V) (d : ℕ) (θ δ ε ν : ℝ)
    (K : Trial V C m → Prop) (paint : V → Option C) : Prop where
  names : Y' = switched G Y (packSites K)
    (packEdges G R F u (short A B (remain (actual G R u))) K)
  matchings : ∀ c, G.Matching (Y' c)
  separate : Pairwise fun i j => Disjoint (Y' i) (Y' j)
  allowed : ∀ c, Y' c ⊆ U c ∪ (R \ F)
  protectedEdges : ∀ c, Disjoint (Y' c) F
  outside : ∀ c v, ¬changed K c v → G.star (Y' c) v = G.star (Y c) v
  unique : ∀ v ∈ S, ∀ c e, ¬(G.star (Y' c) v).Nonempty → ¬(G.star (Y' e) v).Nonempty → c = e
  label : ∀ v ∈ S, ∀ c, paint v = some c ↔ ¬(G.star (Y' c) v).Nonempty
  live : ∀ v ∈ O, j v ∈ S
  proper : ∀ x y, (constraint H d θ O L).Adj x y → ∀ c,
    ¬(paint (j x) = some c ∧ paint (j y) = some c)
  light : ∀ c (s : ↥L), ∑ v ∈ O.filter (fun v => paint (j v) = some c),
    (if degreeTo H s.val v / d ≤ θ then degreeTo H s.val v / d else 0) ≤ 2*ν
  waiting : ∀ x (i : Bool), (((O.filter ((if i then H else constraint H d θ O L).Adj x)).filter
    fun y => paint (j y) = none).card : ℝ) ≤ ε*d
  changes : ∀ v, ((univ.filter fun c => G.star (Y' c) v ≠ G.star (Y c) v).card : ℝ) ≤ (Real.log d)^2
  visits : ∀ i c, ((univ.filter fun p => K p ∧ p.1 = c ∧
    ¬Disjoint (System.visits p) (part i)).card : ℝ) ≤ (Real.log d)^2
  individual : ∀ i c, |discrepancy G (Y' c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)| ≤
    (⌈width (A i) (B i) / d⌉₊ : ℝ)
  total : ∀ i, (∑ c, |discrepancy G (Y' c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)|) <
    4*δ*width (A i) (B i)

def Recolored (G : Graph V E) (R F : Finset E) (U : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (e : V → Option I)
    (u ρ g κ ν : ℝ) (W : Finset (Finset V)) (n : ℕ)
    {X : System C S m (τ₁/d) τ} (h : X.Screen)
    (H : SimpleGraph Z) [DecidableRel H.Adj] (O : Finset Z) (L : Finset (Finset Z))
    (j : Z ↪ V) (part : J → Finset V) (θ δ ε : ℝ) : Prop :=
  let f := First.Contacts.light H d θ O L j
  ∃ (T : Table (misses G U S) n) (x : Index (misses G U S) → Pick V n)
    (Y : C → Finset E),
    Mixed G R F U S A B e u ρ T ∧ (∀ i, 0 < T.law.atom i (x i)) ∧
    X.SeparatedPicks h x ∧ Swaps G R F U S A B u x Y d κ g ∧
    (∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)) ∧
    (∀ v, ((univ.filter fun c => v ∈ used x c).card : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)) ∧
    (Pairwise fun i j => Disjoint (ends S x i) (ends S x j)) ∧
    (∀ c, ∀ v ∈ ends S x c, ∀ y ∈ ends S x c, v ≠ y → y ∉ h.near v) ∧
    Light S x f ν ∧ (∀ v ∈ S, X.averageLoss h (ends S x) v ≤ τ) ∧
    ∃ (M : System.Transfers V C) (K : Trial V C m → Prop),
      M.used = used x ∧
      M.inserted = insertPairs G R F u (short A B (remain (actual G R u))) x ∧
      X.Pack M K ∧
      VisitCounts (partSites I part) (coreSites J A B) (coreSize J A B d) δ d K ∧
      (∀ i c, ((testsAt m c (endsIn (A i ∪ B i))).filter K).card ≤ ⌈width (A i) (B i) / d⌉₊) ∧
      ∃ (Y' : C → Finset E) (paint : V → Option C),
        Painted G R F U Y Y' S A B u H O L j part d θ δ ε ν K paint ∧
        ∀ c v, v ∈ S → (¬(G.star (Y' c) v).Nonempty ↔ predicted S (fun c y => y ∈ ends S x c) K c v)

end
end MultiTotal.Walk
