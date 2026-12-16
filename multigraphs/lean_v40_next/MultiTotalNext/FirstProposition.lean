import MultiTotalNext.FirstSelection
import MultiTotalNext.DenseCores

/-!
# Proposition 14.1

For fixed multiplicity t ≥ 4 the same packing and the same simultaneous
tests give both density gaps, all retained degrees, exterior contacts and
walk counts. The walk coefficient in tight and small cores is (1/(10t))².
The density gap applies to unions of arbitrary later cores, in particular
to unions of whole grouped cores and whole bipartite cores.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J t : ℕ} {α : ℕ → ℝ} {β γ r a w : ℝ} (X : G.Extraction D n N J α r a β γ)

def fixedScale (t : ℕ) : ℝ := 1 / (10 * (t : ℝ))

theorem fixedScale_bounds (ht : 4 ≤ t) :
    0 < fixedScale t ∧ fixedScale t ≤ 1 / 40 ∧ 10 * (t : ℝ) * fixedScale t ≤ 1 := by
  have pos : 0 < t := by omega
  have large : (4 : ℝ) ≤ t := by exact_mod_cast ht
  unfold fixedScale
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

namespace Extraction

def FixedFirst (c : Cutoffs N n) (w : ℝ) : Prop :=
  X.FirstBounds c ∧ ∀ S ∈ X.A, 8 * w * D ≤ S.card ∧ 52 / 100 * (D : ℝ) < S.card ∧
    ∀ q : ℕ, ∀ p : ↥S → Finset (Fin q), let C := G.first_retain S p
      ∀ x y : C.vertices, w ^ 2 * (C.shape.size : ℝ) ^ 2 ≤ C.graph.namedWalkCount 3 x y

theorem fixed_first (c : Cutoffs N n) (width : 100 * r ≤ c.ρ) (loss : a ≤ 1 / 10000)
    (lam : c.lam ≤ a / 4) (pos : 0 < w) (cap : w ≤ 1 / 40) : X.FixedFirst c w := by
  refine ⟨X.distinguished c width loss lam, ?_⟩
  intro S hs
  have small : 100 * r ≤ 1 / 20 := width.trans (c.width.trans (by norm_num))
  have large := first_ungrouped (X.first.core S hs) small X.positive
  refine ⟨?_, large, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 8 * w ≤ 52 / 100)
      (Nat.cast_nonneg D)) large.le
  · intro q p
    exact (G.first_retain S p).fixed_first_walks rfl rfl (X.first.core S hs) small
      (by linarith) pos.le cap

def FixedGaps (T : X.later.Tests) : Prop :=
  let Z := X.later.absorb T
  (∀ U ⊆ Z.exterior G D, U.card ≤ N * D →
    2 * ((G.inside U).card : ℝ) ≤ (1 - β) * D * U.card) ∧
  ∀ (R : Finset (Finset V)) (Y : Finset V), Y ⊆ Z.exterior G D → γ * D / 4 ≤ Y.card →
    let U := X.later.enlarged_union T R ∪ Y
    U.Nonempty → U.card ≤ N * D →
    2 * ((G.inside U).card : ℝ) ≤ (1 - β) * D * U.card

theorem fixed_gaps (T : X.later.Tests) : X.FixedGaps T :=
  ⟨X.later.outside_gap T, fun R _ sub size => X.later.union_gap T R sub size⟩

def FixedWalks (c : Cutoffs N n) (w : ℝ) : Prop :=
  let P := X.later
  let T := P.tests c
  ∀ (s : P.cores) (q : ℕ) (p : V → Finset (Fin q)),
    let C := P.core T s p
    let j := (P.data s).j
    let L := (P.data s).L
    (T.test s ∧ ∀ x y : C.vertices, C.shape.admissible x y →
      w ^ 2 * (C.shape.size : ℝ) ^ 2 ≤ C.graph.namedWalkCount 3 x y) ∨
    (¬T.test s ∧ 3 ≤ L ∧ L ≤ j ∧ j ≤ J ∧ Odd L ∧
      ∀ x y : C.vertices, C.shape.admissible x y →
      (C.shape.size : ℝ) ^ (L - 1) / j ≤ C.graph.namedWalkCount L x y)

theorem fixed_walks (c : Cutoffs N n) (hm : G.mu ≤ t) (tp : 0 < t)
    (pos : 0 < w) (scale : 10 * (t : ℝ) * w ≤ 1) (large : 1 ≤ w ^ 2 * D)
    (width : 2 * c.ρ ≤ w ^ 2) : X.FixedWalks c w := by
  let P := X.later
  let T := P.tests c
  intro s q p
  let C := P.core T s p
  by_cases test : T.test s
  · refine Or.inl ⟨test, ?_⟩
    intro x y adm
    have ends := (admissible_shores (P.L T s) (P.R T s) x y).mp adm
    refine (P.absorb T).fixed_walks C (i := P.left s) rfl rfl X.bound hm tp pos scale
      large ?_ ?_ ?_ ?_ x y ends.1 ends.2
    · intro j v hv
      apply le_trans _ (P.initial_degree j v hv)
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left
        (show 1 / (n : ℝ) ≤ 2 / 10 by linarith only [initial_small c]) _) (Nat.cast_nonneg _)
    · intro j _
      exact (P.low_threshold c j.val.1).trans (by norm_num)
    · exact (P.few_bound c test).trans (mul_le_mul_of_nonneg_right width (sq_nonneg _))
    · exact (P.tested_size c X.bound X.positive test p).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg D))
  · obtain ⟨low, high, odd⟩ := (P.data s).typed.length
    exact Or.inr ⟨test, low, high, (P.data s).index, odd, P.type_walks T s test p⟩

def FixedConclusions (c : Cutoffs N n) (w θ : ℝ) : Prop :=
  let T := X.later.tests c
  X.FixedFirst c w ∧ X.later.FixedPartBounds c T a w ∧ X.FixedWalks c w ∧
    X.FixedGaps T ∧ X.Holes T θ

end Extraction

/-- Uniform in host order. The parameter r is the square root of the
neighborhood sparsity parameter and β is the density gap of Lemma 6.2. -/
theorem proposition_14_1 {t n N : ℕ} (ht : 4 ≤ t) (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (contact : 0 < θ) (tiny : 100 * r ≤ θ ^ 3 / 100)
    (beta : r ^ 2 ≤ θ) (extra : 2 * (t : ℝ) * rate N n ≤ c.θ)
    (pairs : 2 * c.ρ ≤ fixedScale t ^ 2) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → G.delta ≤ D → G.mu ≤ t →
        ∃ X : G.Extraction D n N J α r a β γ, X.FixedConclusions c (fixedScale t) θ := by
  have tp : 0 < t := by omega
  obtain ⟨wp, cap, sc⟩ := fixedScale_bounds ht
  obtain ⟨J, hJ, β, hb, bs, choose⟩ := extraction tp hn hN α pos
  refine ⟨J, hJ, β, hb, bs, max 1 (max ⌈4 / r ^ 2⌉₊ ⌈1 / fixedScale t ^ 2⌉₊), ?_⟩
  intro V E _ _ G _ D hd bound mult
  obtain ⟨dp, more⟩ := max_le_iff.mp hd
  obtain ⟨rd, wd⟩ := max_le_iff.mp more
  have enough : 4 ≤ r ^ 2 * D := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < r ^ 2)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast rd))
  have long : 1 ≤ fixedScale t ^ 2 * D := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < fixedScale t ^ 2)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast wd))
  have rs : r ^ 2 ≤ 1 := pow_le_one₀ rp.le (by linarith only [width, c.width])
  obtain ⟨X⟩ := choose G D dp bound mult r a γ gp rp scale (by linarith)
  exact ⟨X, X.fixed_first c width small lam wp cap,
    X.later.fixed_part_bounds c (X.later.few c) bound dp mult tp sc extra (by linarith),
    X.fixed_walks c mult tp wp sc long pairs, X.fixed_gaps _,
    X.holes _ cost contact rp.le tiny beta rs enough⟩

end
end MultiTotal.Graph
