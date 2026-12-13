import TotalColoring.Selection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Independent trials and thinning coins in Section 8

A first-round outcome records one trial bit and one thinning bit per path.
The thinning probabilities are computed from the trial law before forming
the product. This constructs a finite law satisfying `Round.Independent`
and computes the exact probability of each selection, including zero rates.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A B : Type*}

namespace Law

/-- Two finite experiments drawn independently. -/
def tensor (μ : Law A) (ν : Law B) : Law (A × B) where
  outcomes := μ.outcomes ×ˢ ν.outcomes
  mass x := μ.mass x.1 * ν.mass x.2
  nonneg x hx := mul_nonneg (μ.nonneg _ (mem_product.mp hx).1) (ν.nonneg _ (mem_product.mp hx).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum, ν.total, mul_one, μ.total]

theorem tensor_event (μ : Law A) (ν : Law B) (E : A × B → Prop) (F : A → Prop) (G : B → Prop)
    (splitE : ∀ x y, E (x, y) ↔ F x ∧ G y) :
    (μ.tensor ν).prob E = μ.prob F * ν.prob G := by
  classical
  unfold prob tensor
  dsimp only
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hx : F x <;> by_cases hy : G y <;> simp [splitE, hx, hy]

theorem prob_true (μ : Law A) : μ.prob (fun _ => True) = 1 := by
  simp [prob, μ.total]

theorem tensor_first (μ : Law A) (ν : Law B) (F : A → Prop) :
    (μ.tensor ν).prob (fun x => F x.1) = μ.prob F := by
  rw [tensor_event μ ν _ F (fun _ => True) (by simp), prob_true, mul_one]

end Law

/-- Probability of the observed bit at one coordinate. -/
def bitMass (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

private theorem sum_bits (f : Bool → ℝ) : ∑ b, f b = f true + f false := by
  have h : (univ : Finset Bool) = {true, false} := by ext b; cases b <;> simp
  rw [h, sum_insert (by simp), sum_singleton]

variable [Fintype P] [DecidableEq P]

/-- Product of independent Bernoulli distributions, with arbitrary rates
in the closed unit interval. -/
def bernoulli (r : P → ℝ) (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) : Law (P → Bool) where
  outcomes := univ
  mass x := ∏ p, bitMass (r p) (x p)
  nonneg x _ := by
    apply prod_nonneg
    intro p _
    unfold bitMass
    split
    · exact (hr p).1
    · exact sub_nonneg.mpr (hr p).2
  total := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun p b => bitMass (r p) b)]
    apply prod_eq_one
    intro p _
    rw [sum_bits]
    simp [bitMass]

open scoped Classical in
/-- The probability of arbitrary simultaneous coordinate restrictions
factors into one-dimensional sums. -/
theorem coordinate_product (r : P → ℝ) (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1)
    (E : P → Bool → Prop) :
    (bernoulli r hr).prob (fun x => ∀ p, E p (x p)) =
      ∏ p, ∑ b : Bool, if E p b then bitMass (r p) b else 0 := by
  classical
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  unfold Law.prob bernoulli
  dsimp only
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ p, E p (x p)
  · simp [h]
  · obtain ⟨p, hp⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ p) (by simp [hp])).symm

/-- Prescribing successes on U and failures on V. No restriction is
placed on the coordinates outside their union. -/
def pattern (U V : Finset P) (x : P → Bool) : Prop :=
  (∀ p ∈ U, x p = true) ∧ (∀ p ∈ V, ¬ x p = true)

theorem bernoulli_pattern (r : P → ℝ) (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1)
    (U V : Finset P) (h : Disjoint U V) :
    (bernoulli r hr).prob (pattern U V) =
      (∏ p ∈ U, r p) * ∏ p ∈ V, (1 - r p) := by
  classical
  let E (p : P) (b : Bool) := (p ∈ U → b = true) ∧ (p ∈ V → ¬ b = true)
  have he : pattern U V = (fun x => ∀ p, E p (x p)) := by
    funext x
    apply propext
    exact ⟨fun hx p => ⟨hx.1 p, hx.2 p⟩, fun hx => ⟨fun p => (hx p).1, fun p => (hx p).2⟩⟩
  rw [he, coordinate_product]
  calc
    _ = ∏ p, (if p ∈ U then r p else 1) * (if p ∈ V then 1 - r p else 1) := by
      apply prod_congr rfl
      intro p _
      rw [sum_bits]
      by_cases hu : p ∈ U
      · have hv := disjoint_left.mp h hu
        simp [E, bitMass, hu, hv]
      · by_cases hv : p ∈ V <;> simp [E, bitMass, hu, hv]
    _ = _ := by rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]

theorem bernoulli_rate (r : P → ℝ) (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (p : P) :
    (bernoulli r hr).prob (fun x => x p = true) = r p := by
  have h : pattern {p} ∅ = (fun x => x p = true) := by
    funext x
    simp [pattern]
  rw [← h, bernoulli_pattern _ _ _ _ (by simp)]
  simp

/-- Data fixed before drawing the first trials. -/
structure TrialPlan (P : Type*) where
  rate : P → ℝ
  unit : ∀ p, 0 ≤ rate p ∧ rate p ≤ 1
  conflicts : P → Finset P
  noSelf : ∀ p, p ∉ conflicts p
  watched : Finset P

namespace TrialPlan

variable (D : TrialPlan P)

def trials : Law (P → Bool) := bernoulli D.rate D.unit

def live (p : P) (x : P → Bool) : Prop :=
  x p = true ∧ ∀ z ∈ D.conflicts p, ¬ x z = true

/-- Determine the survival probability from the trial law alone. -/
def survival (p : P) : ℝ := D.trials.prob (D.live p)

theorem survival_eq (p : P) :
    D.survival p = D.rate p * ∏ z ∈ D.conflicts p, (1 - D.rate z) := by
  have hd : Disjoint ({p} : Finset P) (D.conflicts p) := by simp [D.noSelf]
  have he : D.live p = pattern {p} (D.conflicts p) := by
    funext x
    simp [live, pattern]
  unfold survival trials
  rw [he, bernoulli_pattern _ _ _ _ hd, prod_singleton]

def keep (p : P) : ℝ :=
  if 0 < D.survival p then min 1 (D.rate p / 2 / D.survival p) else 1

theorem keep_unit (p : P) : 0 ≤ D.keep p ∧ D.keep p ≤ 1 := by
  unfold keep
  split
  · rename_i h
    exact ⟨le_min zero_le_one (div_nonneg (div_nonneg (D.unit p).1 (by norm_num))
      h.le), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

def coins : Law (P → Bool) := bernoulli D.keep D.keep_unit

/-- The trial and coin vectors use separate coordinates. -/
def draw : Round ((P → Bool) × (P → Bool)) P where
  law := D.trials.tensor D.coins
  trial p x := x.1 p = true
  coin p x := x.2 p = true
  conflicts := D.conflicts
  noSelf := D.noSelf
  watched := D.watched

theorem draw_rate (p : P) : D.draw.rate p = D.rate p := by
  exact (D.trials.tensor_first D.coins (fun x => x p = true)).trans
    (bernoulli_rate D.rate D.unit p)

theorem draw_survival (p : P) : D.draw.law.prob (D.draw.survives p) = D.survival p :=
  D.trials.tensor_first D.coins (D.live p)

theorem draw_thinning (p : P) : D.draw.thinning p = D.keep p := by
  unfold Round.thinning
  rw [draw_survival, draw_rate]
  rfl

theorem draw_coin (p : P) : D.draw.law.prob (D.draw.coin p) = D.draw.thinning p := by
  have h := D.trials.tensor_event D.coins (D.draw.coin p) (fun _ => True)
    (fun y => y p = true) (by intro x y; simp [draw])
  rw [Law.prob_true, one_mul] at h
  rw [draw_thinning]
  exact h.trans (bernoulli_rate D.keep D.keep_unit p)

theorem draw_selected (p : P) :
    D.draw.law.prob (D.draw.selected p) = D.survival p * D.keep p := by
  have h := D.trials.tensor_event D.coins (D.draw.selected p) (D.live p)
    (fun y => y p = true) (fun _ _ => Iff.rfl)
  exact h.trans (congrArg (fun r => D.survival p * r) (bernoulli_rate D.keep D.keep_unit p))

/-- The cylinder identity used to force two paths in the first round. -/
theorem draw_independent : D.draw.Independent := by
  intro p q hpq
  let S : Finset P := {p, q}
  let T := D.draw.blockers p q
  have hd : Disjoint S T := by
    exact disjoint_left.mpr fun _ hz hT => (mem_sdiff.mp hT).2 hz
  have he := D.trials.tensor_event D.coins (D.draw.event p q)
    (pattern S T) (pattern S ∅) (by
      intro x y
      simp [Round.event, pattern, S, T, draw, and_assoc, and_left_comm, and_comm])
  unfold trials coins at he
  rw [bernoulli_pattern _ _ _ _ hd, bernoulli_pattern _ _ _ _ (by simp)] at he
  have hS (r : P → ℝ) : ∏ z ∈ S, r z = r p * r q := by
    unfold S
    rw [prod_insert (by simpa using hpq), prod_singleton]
  rw [hS, hS, prod_empty, mul_one] at he
  refine he.trans ?_
  simp only [draw_rate, draw_thinning, T]
  ring

/-- The selected probability equals the smaller of the survival
probability and the target. No positivity assumption on the rate is needed. -/
theorem selected_min (p : P) :
    D.draw.law.prob (D.draw.selected p) = min (D.survival p) (D.rate p / 2) := by
  rw [draw_selected]
  unfold keep
  have hr : 0 ≤ D.rate p / 2 := div_nonneg (D.unit p).1 (by norm_num)
  split
  · rename_i hs
    rcases le_total (D.survival p) (D.rate p / 2) with h | h
    · rw [min_eq_left h, min_eq_left ((le_div_iff₀ hs).mpr (by simpa using h)), mul_one]
    · rw [min_eq_right h, min_eq_right ((div_le_iff₀ hs).mpr (by simpa using h))]
      field_simp
  · rename_i hs
    rw [min_eq_left ((le_of_not_gt hs).trans hr), mul_one]

/-- At first-round conflict load at most one half, the thinning hits its
target exactly. The load bound in the manuscript is one hundredth. -/
theorem selected_exact (p : P) (hload : ∑ z ∈ D.conflicts p, D.rate z ≤ 1 / 2) :
    D.draw.law.prob (D.draw.selected p) = D.rate p / 2 := by
  rw [selected_min, min_eq_right_iff, survival_eq]
  have hp := failure_product (D.conflicts p) D.rate (fun z => (D.unit z).1)
    (fun z => (D.unit z).2)
  have hlo : 1 / 2 ≤ ∏ z ∈ D.conflicts p, (1 - D.rate z) := by linarith only [hload, hp]
  linarith only [mul_le_mul_of_nonneg_left hlo (D.unit p).1]

/-- The first-round gain for the explicit product space. Counting just
the first-round watched selections suffices. -/
theorem saving {I : Type*} (M : Menu I P) (f : P → ℝ) {β Δ : ℝ} (hΔ : 0 < Δ)
    (hrate : ∀ p, D.rate p = f p / (500 * Δ)) (hf : ∀ p, 0 ≤ f p)
    (hpairs : β * Δ ^ 2 / 20 ≤ M.pairs.card)
    (h₁ : ∀ i ∈ M.pairs, 1 / 2 ≤ ∑ p ∈ M.first i, f p)
    (h₂ : ∀ i ∈ M.pairs, ∀ p ∈ M.first i, 1 / 2 ≤ ∑ q ∈ M.second i p, f q)
    (hcomp : ∀ w ∈ M.choices, D.draw.Compatible w.2.1 w.2.2)
    (hinj : Set.InjOn Choice.paths (M.choices : Set (Choice I P)))
    (hblock : ∀ w ∈ M.choices, ∑ z ∈ D.draw.blockers w.2.1 w.2.2, D.rate z ≤ 1 / 50) :
    β / 160000000 ≤ D.draw.law.prob (fun ω => 2 ≤ (D.draw.picked ω).card) := by
  refine first_round_saving D.draw M (fun ω => (D.draw.picked ω).card) f hΔ
    (fun _ => le_rfl) D.draw_independent ?_ hf hpairs h₁ h₂ hcomp hinj ?_
  · exact fun p => (D.draw_rate p).trans (hrate p)
  · simpa only [draw_rate] using hblock

end TrialPlan

end

end TotalColoring.Selection
