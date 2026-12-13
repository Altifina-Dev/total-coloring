import TotalColoring.ExtractionPacking

/-!
# The density gap at the larger scale

A candidate comes with its two parts, an actual induced embedding of its
ambient graph, and the degree and walk bounds of the double-cover lemma.
We maximize the covered order among disjoint candidates. A competing
packing inside a dense set then proves the exterior and replacement bounds.
The comparison uses the sizes before adding any vertices to tight parts.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} (G : SimpleGraph V) {d K : ℕ} {L r ε : ℝ} {σ : ℕ → ℝ}

/-- The original ambient vertices of a projected core. Its inherited
graph is induced in `G`, so the core retains precisely the required edges. -/
def StageCore (d : ℕ) (L r : ℝ) (σ : ℕ → ℝ) (K : ℕ) (W : Finset V) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (J : SimpleGraph Z) (_ : DecidableRel J.Adj)
    (f : Z ↪ V) (n i : ℕ) (C : CleanCover J d L r σ i) (X : Finset (Z ⊕ Z)),
    (∀ x y, J.Adj x y ↔ G.Adj (f x) (f y)) ∧ Fintype.card Z ≤ n ∧ (n : ℝ) ≤ L * d ∧
    1 ≤ i ∧ i ≤ K ∧ CoreBounds C n ∧ X ∈ C.P ∧ W = (C.core X).map f

variable [Fintype V] [DecidableRel G.Adj]

/-- Apply the double-cover lemma to the induced graph on `U`. The two
subtype inclusions compose to a single embedding in the input graph. -/
theorem pack_dense (reg : G.IsRegularOfDegree d) (hd : 0 < d) (hr : 0 < r)
    (small : L * r ≤ 1 / 40) (h : Hierarchy L σ K)
    {U : Finset V} (ne : U.Nonempty) (order : (U.card : ℝ) ≤ L * d)
    (dense : (1 - r ^ 2) * d * U.card ≤ ∑ x ∈ U, degreeTo G U x) :
    ∃ (i : ℕ) (Q : Finset (Finset V)), 1 ≤ i ∧ i ≤ K ∧
      Packing (StageCore G d L r σ K) U Q ∧
      (U.card : ℝ) ≤ (covered Q).card + errorAt L r σ i * d := by
  let H := G.induce (U : Set V)
  have cap (x : (U : Set V)) : H.degree x ≤ d := by
    have le := degreeTo_le G reg U x.val
    rw [degreeTo_eq_induce G U x] at le
    exact_mod_cast le
  have cc : Fintype.card (U : Set V) = U.card := by simp
  have size : (Fintype.card (U : Set V) : ℝ) ≤ L * d := by rw [cc]; exact order
  have mass : (1 - r ^ 2) * d * Fintype.card (U : Set V) ≤ 2 * (H.edgeFinset.card : ℝ) := by
    rw [cc]
    rw [sum_degreeTo_self] at dense
    exact dense
  let _ : Nonempty (U : Set V) := ne.to_subtype
  obtain ⟨S, _, i, hi, hk, _, C, bounds⟩ := dense_cores H hd hr small cap size mass h
  let J := H.induce (S : Set (U : Set V))
  let f : (S : Set (U : Set V)) ↪ V :=
    ⟨fun x => x.val.val, fun _ _ e => Subtype.ext (Subtype.ext e)⟩
  have add (W : Finset (S : Set (U : Set V))) (hw : W ∈ C.cores) :
      StageCore G d L r σ K (W.map f) := by
    obtain ⟨X, hx, rfl⟩ := bounds.represented W hw
    have sc : Fintype.card (S : Set (U : Set V)) ≤ Fintype.card (U : Set V) :=
      Fintype.card_le_of_injective (fun x : (S : Set (U : Set V)) => x.val) Subtype.val_injective
    exact ⟨_, inferInstance, J, inferInstance, f, _, i, C, X,
      fun _ _ => Iff.rfl, sc, size, hi, hk, bounds, hx, rfl⟩
  obtain ⟨Q, pack, volume⟩ := packing_map (U := U) f C.cores bounds.disjoint
    (fun x => x.val.property) add
  refine ⟨i, Q, hi, hk, pack, ?_⟩
  rw [volume, ← cc]
  exact bounds.covered

/-- An eligible replacement set meets each chosen core either wholly or
not at all. The uncovered vertices pay for the losses in the new packing. -/
theorem replacement_gap (reg : G.IsRegularOfDegree d) (hd : 0 < d) (hr : 0 < r)
    (small : L * r ≤ 1 / 40) (h : Hierarchy L σ K)
    {Y U : Finset V} {P : Finset (Finset V)}
    (maximal : Maximum (StageCore G d L r σ K) Y P)
    (sub : U ⊆ Y) (order : (U.card : ℝ) ≤ L * d) (full : Whole P U)
    (gain : ∀ i, 1 ≤ i → i ≤ K → errorAt L r σ i * d < (U \ covered P).card) :
    ∑ x ∈ U, degreeTo G U x ≤ (1 - r ^ 2) * d * U.card := by
  by_contra! dense
  have ne : U.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at dense
    simp at dense
  obtain ⟨i, Q, hi, hk, pack, size⟩ := pack_dense G reg hd hr small h ne order dense.le
  have compare : ((U \ covered P).card : ℝ) + (covered Q).card ≤ U.card := by
    exact_mod_cast maximal.exchange sub full pack
  linarith only [gain i hi hk, compare, size]

/-- In particular, every small set in the exterior has a density gap. -/
theorem exterior_gap (reg : G.IsRegularOfDegree d) (hd : 0 < d) (hr : 0 < r)
    (small : L * r ≤ 1 / 40) (h : Hierarchy L σ K)
    {Y U : Finset V} {P : Finset (Finset V)}
    (maximal : Maximum (StageCore G d L r σ K) Y P)
    (sub : U ⊆ Y) (order : (U.card : ℝ) ≤ L * d) (outside : Disjoint U (covered P)) :
    ∑ x ∈ U, degreeTo G U x ≤ (1 - r ^ 2) * d * U.card := by
  by_contra! dense
  have big : (1 - r ^ 2) * d < (U.card : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (U.card : ℝ) by positivity)
    apply lt_of_lt_of_le dense
    calc
      _ ≤ ∑ _x ∈ U, (U.card : ℝ) := sum_le_sum fun x _ => degreeTo_le_card G U x
      _ = _ := by simp
  apply not_le_of_gt dense
  apply replacement_gap G reg hd hr small h maximal sub order
  · intro W hw
    exact Or.inl (outside.mono_right (fun x hx => mem_covered.mpr ⟨W, hw, hx⟩))
  · intro i hi hk
    rw [sdiff_eq_self_of_disjoint outside]
    have rsmall : r ≤ 1 / 40 := by
      linarith only [small, mul_le_mul_of_nonneg_right h.scale hr.le]
    have cmp : errorAt L r σ i ≤ 1 - r ^ 2 := by
      nlinarith only [h.error_bound small hi hk, rsmall, hr]
    exact (mul_le_mul_of_nonneg_right cmp (by positivity)).trans_lt big

/-- The two density gaps hold simultaneously. `w²` is the first-scale
parameter `β` and `r²` is the second-scale parameter `β_*`. -/
structure TwoScales (d : ℕ) (μ w L r : ℝ) (σ : ℕ → ℝ) (K : ℕ)
    (A P : Finset (Finset V)) : Prop where
  first : FirstFamily G d w μ A
  second : Maximum (StageCore G d L r σ K) (univ \ covered A) P
  small : ∀ U : Finset V, U.card ≤ d → Disjoint U (covered A) →
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - 50 * w ^ 2) * d * U.card
  exterior : ∀ U : Finset V, (U.card : ℝ) ≤ L * d → Disjoint U (covered A) →
    Disjoint U (covered P) →
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - r ^ 2) * d * U.card
  replacement : ∀ U : Finset V, (U.card : ℝ) ≤ L * d → Disjoint U (covered A) → Whole P U →
    (∀ i, 1 ≤ i → i ≤ K → errorAt L r σ i * d < (U \ covered P).card) →
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - r ^ 2) * d * U.card

theorem two_scale_extraction (reg : G.IsRegularOfDegree d) (hd : 0 < d)
    {w μ : ℝ} (hw : 0 < w) (scale : 160 * w ≤ μ) (mu : μ ≤ 1 / 4)
    (hr : 0 < r) (small : L * r ≤ 1 / 40) (h : Hierarchy L σ K) :
    ∃ A P : Finset (Finset V), TwoScales G d μ w L r σ K A P := by
  obtain ⟨A, first⟩ := first_family G reg hd hw scale mu
  obtain ⟨P, maximal⟩ := exists_maximum (StageCore G d L r σ K) (univ \ covered A)
  have incl (U : Finset V) (out : Disjoint U (covered A)) : U ⊆ univ \ covered A :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp out hx⟩
  refine ⟨A, P, first, maximal, ?_, ?_, ?_⟩
  · intro U cap out
    apply first.edge_bound G cap
    exact fun W hw => out.mono_right (fun x hx => mem_covered.mpr ⟨W, hw, hx⟩)
  · intro U cap out away
    rw [← sum_degreeTo_self]
    exact exterior_gap G reg hd hr small h maximal (incl U out) cap away
  · intro U cap out whole gain
    rw [← sum_degreeTo_self]
    exact replacement_gap G reg hd hr small h maximal (incl U out) cap whole gain

end

end TotalColoring.Extraction
