import MultiEarly.Boundary
import MultiEarly.Signed

/-! Initial and final estimates on the expanded graph. The core
index covers grouped ordinary cores and every bipartite core.
The part index also includes the ungrouped ordinary parts.
Their boundary counts restrict the edge set at each vertex. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I C J Z : Type} [Fintype V] [DecidableEq V] [Fintype C]
    [Fintype E] [DecidableEq E] [Fintype Z]

inductive PartType where
  | grouped (representatives : ℕ)
  | ordinary
  | paired

def PartType.cap (r d : ℕ) (β : ℝ) : PartType → ℝ
  | .grouped t => t
  | .ordinary => β*d
  | .paired => 2+β*d^2/r

def PartType.ungrouped : PartType → Prop
  | .grouped _ => False
  | _ => True

structure Layout (V E I J : Type) where
  grouped : I → Bool
  kind : J → PartType
  part : J → Finset V
  boundary : J → Finset E
  beta : J → ℝ

def coreBound (grouped : Bool) (r : ℕ) (w : ℝ) : ℝ :=
  if grouped then 2.9*w else r

def wrong (G : Graph V E) (U : C → Finset E) (A : Finset V) : ℝ :=
  ((univ.filter fun c =>
    (A.filter fun v => (G.star (U c) v).Nonempty).card % 2 ≠ A.card % 2).card : ℝ)

structure Initial (G : Graph V E) (U : C → Finset E) (A B : I → Finset V)
    (P : Layout V E I J) (d : ℕ) (γ η : ℝ) : Prop where
  parity : ∀ i, B i = ∅ → wrong G U (A i) ≤ 1.4*width (A i) (B i)
  individual : ∀ i, (B i).Nonempty → ∀ c, |discrepancy G (U c) (A i) (B i)| ≤ 2
  total : ∀ i, (B i).Nonempty →
    (∑ c, |discrepancy G (U c) (A i) (B i)|) ≤
      coreBound (P.grouped i) (Fintype.card C) (width (A i) (B i))
  balance : ∀ i, (B i).Nonempty → |∑ c, discrepancy G (U c) (A i) (B i)| ≤ 5*η*d
  each : ∀ k c, boundaryHits G (P.boundary k) (U c) (P.part k) ≤
    (P.kind k).cap (Fintype.card C) d (P.beta k) + (d:ℝ)^((7:ℝ)/8)
  all : ∀ k, (P.kind k).ungrouped →
    |(∑ c, boundaryHits G (P.boundary k) (U c) (P.part k)) - Fintype.card C * P.beta k*d| ≤
      (2300+8200/γ)*d

structure ChangesScale (m d : ℕ) (γ : ℝ) : Prop where
  length : (((2*m+4)*⌊(Real.log d)^2⌋₊ : ℕ):ℝ) ≤ (d:ℝ)^((7:ℝ)/8)
  logs : (Real.log d)^2 ≤ (d:ℝ)^((7:ℝ)/8)
  sum : d*(2*(d:ℝ)^((7:ℝ)/8)) + (2300+8200/γ)*d ≤ (d:ℝ)^((19:ℝ)/10)

variable [DecidableEq C]

structure Early (G : Graph V E) (R : Finset E) (U : C → Finset E)
    (A B : I → Finset V) (P : Layout V E I J) (S : Finset V)
    (H : SimpleGraph Z) [DecidableRel H.Adj] (O : Finset Z) (L : Finset (Finset Z))
    (j : Z ↪ V) (d : ℕ) (η g κ δ θ ε ν : ℝ)
    (Y Y' : C → Finset E) (paint : V → Option C) : Prop where
  matchings : ∀ c, G.Matching (Y' c)
  separate : Pairwise fun i j => Disjoint (Y' i) (Y' j)
  allowed : ∀ c, Y' c ⊆ U c ∪ R
  unique : ∀ v ∈ S, ∀ c e, ¬(G.star (Y' c) v).Nonempty → ¬(G.star (Y' e) v).Nonempty → c = e
  label : ∀ v ∈ S, ∀ c, paint v = some c ↔ ¬(G.star (Y' c) v).Nonempty
  live : ∀ v ∈ O, j v ∈ S
  proper : ∀ x y, (constraint H d θ O L).Adj x y → ∀ c,
    ¬(paint (j x) = some c ∧ paint (j y) = some c)
  light : ∀ c (s : ↥L), ∑ v ∈ O.filter (fun v => paint (j v) = some c),
    (if degreeTo H s.val v / d ≤ θ then degreeTo H s.val v / d else 0) ≤ 2*ν
  waiting : ∀ x (i : Bool), (((O.filter ((if i then H else constraint H d θ O L).Adj x)).filter
    fun y => paint (j y) = none).card : ℝ) ≤ ε*d
  parity : ∀ i, B i = ∅ → wrong G Y' (A i) ≤ (1.4+κ+4*δ)*width (A i) (B i)
  total : ∀ i, (B i).Nonempty →
    (∑ c, |discrepancy G (Y' c) (A i) (B i)|) ≤
      coreBound (P.grouped i) (Fintype.card C) (width (A i) (B i)) + (κ+4*δ)*width (A i) (B i)
  balance : ∀ i, (B i).Nonempty →
    |∑ c, discrepancy G (Y' c) (A i) (B i)| ≤ 5*η*d + (κ+4*δ)*width (A i) (B i)
  individual : ∀ i, (B i).Nonempty → ∀ c, |discrepancy G (Y' c) (A i) (B i)| ≤
    (13+2*g)*⌈width (A i) (B i)/d⌉₊
  each : ∀ k c, boundaryHits G (P.boundary k) (Y' c) (P.part k) ≤
    3*(d:ℝ)^((7:ℝ)/8) + (P.kind k).cap (Fintype.card C) d (P.beta k)
  all : ∀ k, (P.kind k).ungrouped →
    |(∑ c, boundaryHits G (P.boundary k) (Y' c) (P.part k)) - Fintype.card C * P.beta k*d| ≤
      (d:ℝ)^((19:ℝ)/10)
  affected : ∀ v, ((univ.filter fun c => G.star (Y' c) v ≠ G.star (U c) v).card:ℝ) ≤
    2*(d:ℝ)^((7:ℝ)/8)
  reserve : ∀ v, ((G.star (R ∩ (univ.biUnion Y ∪ univ.biUnion Y')) v).card:ℝ) ≤
    2*(d:ℝ)^((7:ℝ)/8)

end
end MultiTotal.Shortcut
