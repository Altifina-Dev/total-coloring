import MultiTotalNext.SelectedWalks
import MultiTotalNext.PartBounds
import MultiTotalNext.Joint

/-! Theorem 5.1. The distinguished family and later cores, tests,
constraint graph and padded graph are chosen together. The palette
in the walk statements is arbitrary. No exterior coloring is assumed. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction TotalColoring.Host Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

namespace Extraction

def FirstBounds (c : Cutoffs N n) : Prop :=
  ∀ S ∈ X.A, |(S.card:ℝ)-D| ≤ 2*c.ρ*D ∧ (S.card:ℝ) ≤ ((N:ℝ)+2)*D ∧
    ((G.boundary S).card:ℝ) ≤ 100*r*D^2 ∧
    (∀ x ∈ S, (1-a)*D ≤ ((G.star (G.inside S) x).card:ℝ)) ∧
    (∀ x ∉ S, degreeTo G.underlying S x ≤ (1-c.lam)*D) ∧
    ∀ q : ℕ, ∀ p : ↥S → Finset (Fin q), let C := G.first_retain S p
      ∀ x y : C.vertices, (1/10:ℝ)*(C.shape.size:ℝ)^2 ≤ C.graph.namedWalkCount 3 x y

theorem distinguished (c : Cutoffs N n) (width : 100*r ≤ c.ρ)
    (loss : a ≤ 1/10000) (lam : c.lam ≤ a/4) : X.FirstBounds c := by
  intro S hs
  obtain ⟨size,cut,inner⟩ := X.first_bounds hs
  have small : 100*r ≤ 1/20 := width.trans (c.width.trans (by norm_num))
  have large := mul_le_mul_of_nonneg_right width (Nat.cast_nonneg D (α := ℝ))
  have nonneg : 0 ≤ c.ρ :=
    (show 0 ≤ 4*rate N n by unfold rate; positivity).trans (c.scale.trans c.spread)
  refine ⟨?_,?_,cut,inner,?_,?_⟩
  · linarith only [size,large,mul_nonneg nonneg (Nat.cast_nonneg D (α := ℝ))]
  · linarith only [(abs_le.mp size).2,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg D (α := ℝ)),
      show (0:ℝ) ≤ (N:ℝ)*D by positivity,Nat.cast_nonneg (α := ℝ) D]
  · intro x hx
    exact ((X.first.core S hs).outside x hx).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left lam _) (Nat.cast_nonneg _))
  · intro q p
    exact (G.first_retain S p).first_walks rfl rfl (X.first.core S hs) small (by linarith)

def LaterWalks (c : Cutoffs N n) : Prop :=
  let P := X.later
  let T := P.tests c
  ∀ (s : P.cores) (q : ℕ) (p : V → Finset (Fin q)),
    let C := P.core T s p
    let j := (P.data s).j
    let L := (P.data s).L
    (T.test s ∧ ∀ x y : C.vertices, C.shape.admissible x y →
      (1/10:ℝ)*(C.shape.size:ℝ)^2 ≤ C.graph.namedWalkCount 3 x y) ∨
    (¬T.test s ∧ 3 ≤ L ∧ L ≤ j ∧ j ≤ J ∧ Odd L ∧
      ∀ x y : C.vertices, C.shape.admissible x y →
      (C.shape.size:ℝ)^(L-1)/j ≤ C.graph.namedWalkCount L x y)

/-- Every construction below is attached to one extraction X. The methods
Selection.core_disjoint and Selection.host_away give the disjointness of
the enlarged cores. Selection.union_gap gives the simultaneous second gap. -/
def Conclusions (c : Cutoffs N n) (θ : ℝ) : Prop :=
  X.FirstBounds c ∧ X.later.PartBounds c (X.later.tests c) a ∧ X.LaterWalks c ∧
    X.Holes (X.later.tests c) θ ∧ X.Auxiliary (X.later.tests c)

end Extraction

/-- Uniform in the order of the multigraph. Here r is the square root
of the paper's beta and β below denotes the new density gap. -/
theorem theorem_5_1 {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ θ : ℝ) (gp : 10 < γ*n) (rp : 0 < r) (scale : 160*r ≤ a)
    (small : a ≤ 1/10000) (lam : c.lam ≤ a/4) (width : 100*r ≤ c.ρ)
    (cost : 3*rate N n ≤ 100*r) (ht : 0 < θ) (tiny : 100*r ≤ θ^3/100)
    (beta : r^2 ≤ θ) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c θ := by
  obtain ⟨J,hJ,β,hb,bs,choose⟩ := extraction (by decide : 0 < 2) hn hN α pos
  obtain ⟨D₁,pad⟩ := eventually_ready (L := N) (by exact_mod_cast hN)
  refine ⟨J,hJ,β,hb,bs,max D₁ (max 100 ⌈4/r^2⌉₊),?_⟩
  intro V E _ _ G _ D hd reg mult
  obtain ⟨hpad,scaleD⟩ := max_le_iff.mp hd
  obtain ⟨large,more⟩ := max_le_iff.mp scaleD
  have all : G.delta ≤ D := Finset.sup_le fun v _ => (reg v).le
  have enough : 4 ≤ r^2*D := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < r^2)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast more))
  have rs : r^2 ≤ 1 := by
    exact pow_le_one₀ rp.le (by linarith [width,c.width])
  obtain ⟨X⟩ := choose G D (by omega) all mult r a γ gp rp scale (by linarith)
  refine ⟨X,X.distinguished c width small lam,
    X.later.part_bounds c (X.later.few c) all X.positive mult (by linarith),
    ?_, X.holes _ cost ht rp.le tiny beta rs enough,?_⟩
  · exact fun s _ p => X.later.walks c all large mult s p
  · exact X.auxiliary c (X.later.few c) (pad D hpad) reg mult (by linarith [c.width]) small bs

end
end MultiTotal.Graph
