import TotalColoring.SelectionVacancyRows
import TotalColoring.SelectionVacancyFirst

/-!
# A first-round saving at every later prefix

For a fixed vertex and colour, the remaining combinatorial input is a
family of compatible path pairs with two lower bounds on their weights.
The upper bound on the blocking mass is derived from endpoint rows.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A V C J : Type*}

theorem weight_union (f : P → ℝ) (hf : ∀ p, 0 ≤ f p) [DecidableEq P]
    (U V : Finset P) :
    ∑ p ∈ U ∪ V, f p ≤ (∑ p ∈ U, f p) + ∑ p ∈ V, f p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => hf p)

/-- The labels index the nonadjacent pairs with a fixed order. The
injection forbids counting an unordered pair of paths twice. -/
structure SavingMenu [DecidableEq P] (M : Menu J P) (T : Tests P) (U : Finset P)
    (f : P → ℝ) (β Δ : ℝ) : Prop where
  many : β * Δ ^ 2 / 20 ≤ M.pairs.card
  first : ∀ i ∈ M.pairs, 1 / 2 ≤ ∑ p ∈ M.first i, f p
  second : ∀ i ∈ M.pairs, ∀ p ∈ M.first i, 1 / 2 ≤ ∑ q ∈ M.second i p, f q
  compatible : ∀ w ∈ M.choices, w.2.1 ≠ w.2.2 ∧ w.2.1 ∈ U ∧ w.2.2 ∈ U ∧
    w.2.2 ∉ T.tested w.2.1
  injective : Set.InjOn Choice.paths (M.choices : Set (Choice J P))

namespace Incidence

variable [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C] [Fintype C]
  (I : Incidence P V C) (Y : Finset V) {Δ : ℝ}
  (hΔ : 5 ≤ Δ) (hr : (Fintype.card C : ℝ) ≤ Δ)
  (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
  (f : P → ℝ) (hf : ∀ p, 0 ≤ f p) (hrow : ∀ x c, ∑ p ∈ I.row x c, f p ≤ 1)

include hΔ hr hclosed hf hrow in
theorem tested_weight (p : P) : ∑ q ∈ I.testedAt Y p, f q ≤ 2 * (2 * Δ + 1) := by
  have hw (x : V) : ∑ q ∈ I.observed x (I.colour p), f q ≤ 2 * Δ + 1 := by
    refine le_trans (weight_union f hf _ _) ?_
    linarith only [I.incident_mass f hf hrow x, I.nearby_mass f hf hrow x (I.colour p),
      hr, hclosed x]
  have hnum : (((I.ends p ∩ Y).card : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card inter_subset_left).trans (I.pair p)
  refine le_trans (row_cover _ (I.ends p ∩ Y) (fun v => I.observed v (I.colour p))
    f hf (fun _ h => mem_biUnion.mp h) (fun v _ => hw v)) ?_
  exact mul_le_mul_of_nonneg_right hnum (by linarith only [hΔ])

include hΔ hr hclosed hf hrow in
theorem blocker_weight (L : Round A P)
    (hconf : ∀ p, L.conflicts p ⊆ I.testedAt Y p) (x : V) (c : C)
    (hu : L.watched = I.nearby x c) (p q : P) :
    ∑ z ∈ L.blockers p q, f z ≤ 10 * Δ := by
  have hc (z : P) : ∑ w ∈ L.conflicts z, f w ≤ 2 * (2 * Δ + 1) :=
    (sum_le_sum_of_subset_of_nonneg (hconf z) (fun w _ _ => hf w)).trans
      (I.tested_weight Y hΔ hr hclosed f hf hrow z)
  have hw : ∑ z ∈ L.watched, f z ≤ Δ + 1 := by
    rw [hu]
    linarith only [I.nearby_mass f hf hrow x c, hclosed x]
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show L.blockers p q ⊆ L.watched ∪ L.conflicts p ∪ L.conflicts q from
      fun _ h => (mem_sdiff.mp h).1) (fun w _ _ => hf w)) ?_
  linarith only [weight_union f hf (L.watched ∪ L.conflicts p) (L.conflicts q),
    weight_union f hf L.watched (L.conflicts p), hc p, hc q, hw, hΔ]

variable {R n : ℕ}

/-- A large family of pairs gives the required probability of at least
two selected ends, uniformly through all nonempty prefixes. -/
theorem prefix_saving {D : Policy P R} {B : BitTable P R}
    (hB : D.recipe.calibrated B) (hconf : ∀ p, D.tests.tested p ⊆ I.testedAt Y p)
    {i : Fin R} (hi : i.val = 0) (hσ : D.sigma i = 1 / 1000)
    (hn : 0 < n) (hD : 5 ≤ D.degree) (hr : (Fintype.card C : ℝ) ≤ D.degree)
    (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ D.degree + 1)
    (hf : ∀ p, 0 ≤ D.weight p ∧ D.weight p ≤ 1)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, D.weight p ≤ 1)
    (x : V) (c : C) {β : ℝ} {M : Menu J P}
    (menu : SavingMenu M D.tests (I.nearby x c) D.weight β D.degree) :
    β / 160000000 ≤ B.source.law.prob
      (fun z => 2 ≤ I.colourCount (D.tests.schedule R R) n x c z) := by
  let L := D.tests.view B i (I.nearby x c)
  have hw (p : P) : L.rate p = D.weight p / (500 * D.degree) :=
    (D.tests.view_rate B i _ p).trans (D.initial_rate hB hi hσ hD hf p)
  have hz (p : P) := (hf p).1
  refine first_round_saving L M (I.colourCount (D.tests.schedule R R) n x c)
    D.weight (by linarith only [hD]) ?_ (D.initial_independent hB hi hσ hD hf _)
    hw hz menu.many menu.first menu.second ?_ menu.injective ?_
  · intro z
    exact (card_le_card (D.tests.view_picked B i _ hi hn z)).trans (I.colour_ge _ _ _ _ _)
  · intro w hw'
    obtain ⟨hne, hp, hq, hnq⟩ := menu.compatible w hw'
    exact ⟨hne, hp, hq, fun h => hnq (mem_erase.mp h).2,
      fun h => hnq (D.tests.symm _ _ (mem_erase.mp h).2)⟩
  · intro w _
    have hl (p : P) : L.conflicts p ⊆ I.testedAt Y p :=
      fun z h => hconf p (mem_erase.mp h).2
    have hu := I.blocker_weight Y hD hr hclosed D.weight hz hrow L hl x c rfl w.2.1 w.2.2
    have he : ∑ z ∈ L.blockers w.2.1 w.2.2, L.rate z =
        (∑ z ∈ L.blockers w.2.1 w.2.2, D.weight z) / (500 * D.degree) := by
      simp only [hw, div_eq_mul_inv, sum_mul]
    rw [he]
    apply (div_le_iff₀ (by linarith only [hD] : 0 < 500 * D.degree)).mpr
    linarith only [hu]

end Incidence

end

end TotalColoring.Selection
