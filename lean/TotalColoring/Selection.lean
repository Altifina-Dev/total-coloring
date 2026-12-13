import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-round saving and vacancy in Section 8 of the v66 preprint

For one fixed vertex and colour, the watched paths are those with an end in
the closed neighbourhood. Two compatible trials, their thinning coins and
the failure of all other watched or conflicting trials force at least two
selected ends. Recovering the pair from the successful watched trials makes
these events disjoint. The finite law below takes the required independent
coin probabilities as input.

The inputs from the graph include the admissible path rows, their mass,
the absence of duplicate unordered path pairs, and the trial budget for
the other paths. The endpoint count can include all later rounds. Its mean
and the covariance estimate are separate inputs to the vacancy bounds.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {Ω I P : Type*}

/-- A finite probability distribution, allowing zero-mass outcomes. -/
structure Law (Ω : Type*) where
  outcomes : Finset Ω
  mass : Ω → ℝ
  nonneg : ∀ ω ∈ outcomes, 0 ≤ mass ω
  total : ∑ ω ∈ outcomes, mass ω = 1

namespace Law

variable (μ : Law Ω)

open scoped Classical in
def prob (E : Ω → Prop) : ℝ :=
  ∑ ω ∈ μ.outcomes, if E ω then μ.mass ω else 0

def mean (N : Ω → ℕ) : ℝ :=
  ∑ ω ∈ μ.outcomes, μ.mass ω * N ω

theorem prob_nonneg (E : Ω → Prop) : 0 ≤ μ.prob E := by
  apply sum_nonneg
  intro ω hω
  split
  · exact μ.nonneg ω hω
  · exact le_rfl

theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.prob E ≤ μ.prob F := by
  classical
  apply sum_le_sum
  intro ω hω
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · simp only [hE, ite_false]
    split
    · exact μ.nonneg ω hω
    · exact le_rfl

/-- Charge each event to its unique outcome label. -/
theorem pack (s : Finset I) (E : I → Ω → Prop) (F : Ω → Prop)
    (sub : ∀ i ∈ s, ∀ ω, E i ω → F ω)
    (unique : ∀ i ∈ s, ∀ j ∈ s, ∀ ω, E i ω → E j ω → i = j) :
    ∑ i ∈ s, μ.prob (E i) ≤ μ.prob F := by
  classical
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro ω hω
  by_cases h : ∃ i ∈ s, E i ω
  · obtain ⟨i, hi, he⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simp [he, sub i hi ω he]
    · intro j hj hji
      exact ite_eq_right fun hj' => hji (unique j hj i hi ω hj' he)
  · have hzero : ∀ i ∈ s, (if E i ω then μ.mass ω else 0) = 0 :=
      fun i hi => ite_eq_right fun he => h ⟨i, hi, he⟩
    rw [sum_eq_zero hzero]
    split
    · exact μ.nonneg ω hω
    · exact le_rfl

/-- Equation (8.2) before the estimate on the mean. Every second or
subsequent end saves at least one unit in the first-moment bound. -/
theorem vacancy_from_mean (N : Ω → ℕ) :
    1 - μ.mean N + μ.prob (fun ω => 2 ≤ N ω) ≤ μ.prob (fun ω => N ω = 0) := by
  classical
  unfold prob mean
  rw [← μ.total, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro ω hω
  by_cases h : N ω = 0
  · simp [h]
  by_cases h' : N ω = 1
  · simp [h']
  have hn : 2 ≤ N ω := by omega
  have hn' : (2 : ℝ) ≤ N ω := by exact_mod_cast hn
  simp only [hn, h, ite_true, ite_false]
  linarith only [mul_le_mul_of_nonneg_left hn' (μ.nonneg ω hω)]

end Law

theorem Law.prob_le_one (μ : Law Ω) (E : Ω → Prop) : μ.prob E ≤ 1 := by
  calc
    μ.prob E ≤ ∑ ω ∈ μ.outcomes, μ.mass ω := by
      apply sum_le_sum
      intro ω hω
      split
      · exact le_rfl
      · exact μ.nonneg ω hω
    _ = 1 := μ.total

theorem failure_product (s : Finset P) (q : P → ℝ)
    (h₀ : ∀ p, 0 ≤ q p) (h₁ : ∀ p, q p ≤ 1) :
    1 - ∑ p ∈ s, q p ≤ ∏ p ∈ s, (1 - q p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, sum_insert hp]
    have hsum : 0 ≤ ∑ z ∈ s, q z := sum_nonneg fun z _ => h₀ z
    linarith only [mul_nonneg (h₀ p) hsum,
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h₁ p))]

/-- First-round trials and coins. The relation lists all paths whose trial
would kill an attempt, including paths of other colours. -/
structure Round (Ω P : Type*) where
  law : Law Ω
  trial : P → Ω → Prop
  coin : P → Ω → Prop
  conflicts : P → Finset P
  noSelf : ∀ p, p ∉ conflicts p
  watched : Finset P

namespace Round

variable (R : Round Ω P)

def rate (p : P) := R.law.prob (R.trial p)

def survives (p : P) (ω : Ω) : Prop :=
  R.trial p ω ∧ ∀ z ∈ R.conflicts p, ¬ R.trial z ω

def selected (p : P) (ω : Ω) : Prop :=
  R.survives p ω ∧ R.coin p ω

/-- At zero survival probability the coin may always accept. -/
def thinning (p : P) : ℝ :=
  let s := R.law.prob (R.survives p)
  if 0 < s then min 1 (R.rate p / 2 / s) else 1

theorem thinning_ge_half (p : P) : 1 / 2 ≤ R.thinning p := by
  have hs : R.law.prob (R.survives p) ≤ R.rate p :=
    R.law.prob_mono (fun _ h => h.1)
  unfold thinning
  dsimp only
  split
  · rename_i h
    exact le_min (by norm_num) ((le_div_iff₀ h).mpr (by linarith))
  · norm_num

variable [DecidableEq P]

def blockers (p q : P) : Finset P :=
  (R.watched ∪ R.conflicts p ∪ R.conflicts q) \ {p, q}

def event (p q : P) (ω : Ω) : Prop :=
  R.trial p ω ∧ R.trial q ω ∧ R.coin p ω ∧ R.coin q ω ∧
    ∀ z ∈ R.blockers p q, ¬ R.trial z ω

/-- The particular joint probability needed from independence of the trials
and thinning coins. The trial rates themselves are actual probabilities. -/
def Independent : Prop :=
  ∀ p q, p ≠ q → R.law.prob (R.event p q) =
    (R.rate p * R.rate q) * (R.thinning p * R.thinning q) *
      ∏ z ∈ R.blockers p q, (1 - R.rate z)

theorem event_lower (h : R.Independent) {p q : P} (hne : p ≠ q)
    (hblock : ∑ z ∈ R.blockers p q, R.rate z ≤ 1 / 50) :
    R.rate p * R.rate q / 8 ≤ R.law.prob (R.event p q) := by
  have h₀ : ∀ z, 0 ≤ R.rate z := fun z => R.law.prob_nonneg _
  have h₁ : ∀ z, R.rate z ≤ 1 := fun z => R.law.prob_le_one _
  have hfail : 1 / 2 ≤ ∏ z ∈ R.blockers p q, (1 - R.rate z) :=
    le_trans (by linarith only [hblock]) (failure_product _ _ h₀ h₁)
  have hkeep : 1 / 4 ≤ R.thinning p * R.thinning q := by
    have hp := R.thinning_ge_half p
    have hq := R.thinning_ge_half q
    linarith only [mul_le_mul hp hq (by norm_num) (by linarith)]
  rw [h p q hne]
  have hprod := mul_nonneg (h₀ p) (h₀ q)
  calc
    _ = (R.rate p * R.rate q) * (1 / 4) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hkeep hprod) hfail
      (by norm_num) (mul_nonneg hprod (by linarith))

open scoped Classical in
def successful (ω : Ω) := R.watched.filter (fun z => R.trial z ω)

open scoped Classical in
def picked (ω : Ω) := R.watched.filter (fun z => R.selected z ω)

def Compatible (p q : P) : Prop :=
  p ≠ q ∧ p ∈ R.watched ∧ q ∈ R.watched ∧
    q ∉ R.conflicts p ∧ p ∉ R.conflicts q

/-- The trial event determines its unordered pair. Both paths survive and
pass their coins, giving two distinct watched selections. -/
theorem recover {p q : P} (hc : R.Compatible p q) {ω : Ω} (he : R.event p q ω) :
    R.successful ω = {p, q} ∧ 2 ≤ (R.picked ω).card := by
  classical
  obtain ⟨hne, hp, hq, hpq, hqp⟩ := hc
  obtain ⟨tp, tq, cp, cq, others⟩ := he
  have clean : ∀ z ∈ R.watched ∪ R.conflicts p ∪ R.conflicts q,
      R.trial z ω → z ∈ ({p, q} : Finset P) := by
    intro z hz ht
    by_contra h
    exact others z (mem_sdiff.mpr ⟨hz, h⟩) ht
  have sp : R.selected p ω := by
    refine ⟨⟨tp, ?_⟩, cp⟩
    intro z hz ht
    have hz' := clean z (mem_union_left _ (mem_union_right _ hz)) ht
    simp only [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact R.noSelf _ hz
    · exact hpq hz
  have sq : R.selected q ω := by
    refine ⟨⟨tq, ?_⟩, cq⟩
    intro z hz ht
    have hz' := clean z (mem_union_right _ hz) ht
    simp only [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact hqp hz
    · exact R.noSelf _ hz
  constructor
  · apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨hw, ht⟩ := mem_filter.mp hz
      exact clean z (mem_union_left _ (mem_union_left _ hw)) ht
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hp, tp⟩
      · exact mem_filter.mpr ⟨hq, tq⟩
  · rw [← card_pair hne]
    apply card_le_card
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨hp, sp⟩
    · exact mem_filter.mpr ⟨hq, sq⟩

end Round

/-- Cover a family of paths by rows. Overlapping rows only increase the
upper bound because all weights are nonnegative. -/
theorem row_cover (A : Finset P) (s : Finset I) (row : I → Finset P)
    (f : P → ℝ) (hf : ∀ p, 0 ≤ f p) {u : ℝ}
    (cover : ∀ p ∈ A, ∃ i ∈ s, p ∈ row i)
    (bound : ∀ i ∈ s, ∑ p ∈ row i, f p ≤ u) :
    ∑ p ∈ A, f p ≤ s.card * u := by
  classical
  calc
    _ ≤ ∑ p ∈ A, ∑ i ∈ s, if p ∈ row i then f p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨i, hi, hmem⟩ := cover p hp
      calc
        f p = (if p ∈ row i then f p else 0) := by simp [hmem]
        _ ≤ _ := by
          refine single_le_sum (f := fun j => if p ∈ row j then f p else 0) ?_ hi
          intro j _
          split
          · exact hf p
          · exact le_rfl
    _ ≤ ∑ _ ∈ s, u := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      refine le_trans ?_ (bound i hi)
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun p _ _ => hf p)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- At most four closed neighbourhoods are excluded from a path row.
For each excluded vertex the total weight of paths ending there is at most
`τ₁ / D`. The bound applies separately to either level of `Menu.mass`. -/
theorem admissible_row [DecidableEq P] (all kept : Finset P) (s : Finset I)
    (ending : I → Finset P) (f : P → ℝ) (hf : ∀ p, 0 ≤ f p)
    {D τ τ₁ : ℝ} (hD : 4 ≤ D) (hτ₁ : 0 ≤ τ₁) (hsmall : τ + 5 * τ₁ ≤ 1 / 2)
    (hs : (s.card : ℝ) ≤ 4 * (D + 1))
    (hrow : 1 - τ ≤ ∑ p ∈ all, f p) (hsub : kept ⊆ all)
    (cover : ∀ p ∈ all \ kept, ∃ i ∈ s, p ∈ ending i)
    (bound : ∀ i ∈ s, ∑ p ∈ ending i, f p ≤ τ₁ / D) :
    1 / 2 ≤ ∑ p ∈ kept, f p := by
  have hD₀ : 0 < D := by linarith
  have hloss : ∑ p ∈ all \ kept, f p ≤ 5 * τ₁ := by
    refine le_trans (row_cover _ _ _ _ hf cover bound) ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hD₀).mpr
    have hnum : (s.card : ℝ) ≤ 5 * D := by linarith
    linarith only [mul_le_mul_of_nonneg_right hnum hτ₁]
  rw [← sum_sdiff hsub] at hrow
  linarith only [hrow, hloss, hsmall]

/-- Five closed neighbourhoods in this colour and four endpoints in all
colours give the first-round blocker budget. Rows may overlap. -/
theorem Round.blocker_budget [DecidableEq P] (R : Round Ω P) (p q : P)
    (s : Finset I) (row : I → Finset P) (f : P → ℝ) (hf : ∀ z, 0 ≤ f z)
    {D r : ℝ} (hD : 5 ≤ D) (hr : r ≤ D)
    (hrate : ∀ z, R.rate z = f z / (500 * D))
    (hs : (s.card : ℝ) ≤ 5 * (D + 1) + 4 * r)
    (cover : ∀ z ∈ R.blockers p q, ∃ i ∈ s, z ∈ row i)
    (bound : ∀ i ∈ s, ∑ z ∈ row i, f z ≤ 1) :
    ∑ z ∈ R.blockers p q, R.rate z ≤ 1 / 50 := by
  have hw := row_cover _ _ _ _ hf cover bound
  have hsum : ∑ z ∈ R.blockers p q, R.rate z =
      (∑ z ∈ R.blockers p q, f z) / (500 * D) := by
    simp only [hrate, div_eq_mul_inv, sum_mul]
  rw [hsum]
  apply (div_le_iff₀ (by linarith : 0 < 500 * D)).mpr
  linarith only [hw, hs, hD, hr]

/-- A neighbour pair has a set of first paths and, for each first choice,
a set of second paths that may depend on it. -/
structure Menu (I P : Type*) where
  pairs : Finset I
  first : I → Finset P
  second : I → P → Finset P

abbrev Choice (I P : Type*) := Σ _ : I, Σ _ : P, P

def Menu.choices (M : Menu I P) : Finset (Choice I P) :=
  M.pairs.sigma fun i => (M.first i).sigma (M.second i)

def Choice.paths [DecidableEq P] (w : Choice I P) : Finset P :=
  {w.2.1, w.2.2}

/-- If both surviving rows have mass at least one half, the row pairs
contribute at least one quarter per neighbour pair. -/
theorem Menu.mass (M : Menu I P) (f : P → ℝ) (hf : ∀ p, 0 ≤ f p)
    (h₁ : ∀ i ∈ M.pairs, 1 / 2 ≤ ∑ p ∈ M.first i, f p)
    (h₂ : ∀ i ∈ M.pairs, ∀ p ∈ M.first i, 1 / 2 ≤ ∑ q ∈ M.second i p, f q) :
    (M.pairs.card : ℝ) / 4 ≤ ∑ w ∈ M.choices, f w.2.1 * f w.2.2 := by
  unfold choices
  rw [sum_sigma]
  calc
    _ = ∑ _ ∈ M.pairs, (1 / 4 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [sum_sigma]
      calc
        (1 / 4 : ℝ) ≤ (∑ p ∈ M.first i, f p) * (1 / 2) := by linarith only [h₁ i hi]
        _ ≤ _ := by
          rw [sum_mul]
          apply sum_le_sum
          intro p hp
          change f p * (1 / 2) ≤ ∑ q ∈ M.second i p, f p * f q
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (h₂ i hi p hp) (hf p)

/-- The estimate immediately after (8.2). Here `N` counts all selected ends
in the closed neighbourhood through any round containing the first one.
The sum budget `1/50` is the preprint's `0.02`. -/
theorem first_round_saving [DecidableEq P] (R : Round Ω P) (M : Menu I P)
    (N : Ω → ℕ) (f : P → ℝ) {β D : ℝ} (hD : 0 < D)
    (hcount : ∀ ω, (R.picked ω).card ≤ N ω)
    (hprob : R.Independent) (hrate : ∀ p, R.rate p = f p / (500 * D))
    (hf : ∀ p, 0 ≤ f p)
    (hpairs : β * D ^ 2 / 20 ≤ M.pairs.card)
    (h₁ : ∀ i ∈ M.pairs, 1 / 2 ≤ ∑ p ∈ M.first i, f p)
    (h₂ : ∀ i ∈ M.pairs, ∀ p ∈ M.first i, 1 / 2 ≤ ∑ q ∈ M.second i p, f q)
    (hcomp : ∀ w ∈ M.choices, R.Compatible w.2.1 w.2.2)
    (hinj : Set.InjOn Choice.paths (M.choices : Set (Choice I P)))
    (hblock : ∀ w ∈ M.choices, ∑ z ∈ R.blockers w.2.1 w.2.2, R.rate z ≤ 1 / 50) :
    β / 160000000 ≤ R.law.prob (fun ω => 2 ≤ N ω) := by
  let E (w : Choice I P) := R.event w.2.1 w.2.2
  have hpack : ∑ w ∈ M.choices, R.law.prob (E w) ≤ R.law.prob (fun ω => 2 ≤ N ω) := by
    apply R.law.pack
    · intro w hw ω he
      exact le_trans (R.recover (hcomp w hw) he).2 (hcount ω)
    · intro w hw v hv ω he he'
      apply hinj hw hv
      exact (R.recover (hcomp w hw) he).1.symm.trans (R.recover (hcomp v hv) he').1
  let k : ℝ := 1 / (8 * (500 * D) ^ 2)
  have hk : 0 ≤ k := by unfold k; positivity
  calc
    β / 160000000 = k * (β * D ^ 2 / 20 / 4) := by
      unfold k
      field_simp
      ring
    _ ≤ k * ∑ w ∈ M.choices, f w.2.1 * f w.2.2 :=
      mul_le_mul_of_nonneg_left (le_trans (by linarith only [hpairs])
        (M.mass f hf h₁ h₂)) hk
    _ ≤ ∑ w ∈ M.choices, R.law.prob (E w) := by
      rw [mul_sum]
      apply sum_le_sum
      intro w hw
      have h := R.event_lower hprob (hcomp w hw).1 (hblock w hw)
      rw [hrate, hrate] at h
      refine le_trans (le_of_eq ?_) h
      unfold k
      ring
    _ ≤ _ := hpack

open scoped Classical in
/-- Count ends row by row. One row can be a colour at a fixed vertex, or
a vertex in a fixed colour. A path in two rows contributes twice. Here
`u = t / D` for selections through time `t`. -/
theorem Law.expected_ends (μ : Law Ω) (N : Ω → ℕ) (s : Finset I)
    (row : I → Finset P) (E : P → Ω → Prop) (f : P → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ ω ∈ μ.outcomes, (N ω : ℝ) ≤
      ∑ i ∈ s, ∑ p ∈ row i, if E p ω then (1 : ℝ) else 0)
    (hrow : ∀ i ∈ s, ∑ p ∈ row i, f p ≤ 1)
    (hsel : ∀ p, μ.prob (E p) ≤ u * f p) :
    μ.mean N ≤ s.card * u := by
  classical
  calc
    _ ≤ ∑ ω ∈ μ.outcomes, μ.mass ω *
        (∑ i ∈ s, ∑ p ∈ row i, if E p ω then (1 : ℝ) else 0) := by
      exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hc ω hω) (μ.nonneg ω hω)
    _ = ∑ i ∈ s, ∑ p ∈ row i, μ.prob (E p) := by
      simp only [mul_sum, mul_ite, mul_one, mul_zero, prob]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ _ ∈ s, u := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ p ∈ row i, u * f p := sum_le_sum fun p _ => hsel p
        _ ≤ u := by
          rw [← mul_sum]
          simpa using mul_le_mul_of_nonneg_left (hrow i hi) hu
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Equation (8.2) with the mean bounded by the maximum closed degree. -/
theorem Law.colour_first_moment (μ : Law Ω) (N : Ω → ℕ) {t D : ℝ}
    (hmean : μ.mean N ≤ t * (1 + 1 / D)) :
    1 - t * (1 + 1 / D) + μ.prob (fun ω => 2 ≤ N ω) ≤
      μ.prob (fun ω => N ω = 0) := by
  linarith only [μ.vacancy_from_mean N, hmean]

/-- At one vertex over all colours it suffices to use the ordinary
first-moment estimate without the saving. -/
theorem Law.vertex_vacancy (μ : Law Ω) (N : Ω → ℕ) {t r D ε : ℝ}
    (hmean : μ.mean N ≤ t * r / D) (ht : t * r / D ≤ 1 - ε / 8) :
    ε / 8 ≤ 1 - t * r / D ∧ 1 - t * r / D ≤ μ.prob (fun ω => N ω = 0) := by
  constructor
  · linarith only [ht]
  · linarith only [μ.vacancy_from_mean N, hmean, μ.prob_nonneg (fun ω => 2 ≤ N ω)]

/-- The two alternatives in the proof of the colour vacancy estimate.
A smaller neighbourhood gives the sharper mean. In the other case
`first_round_saving` supplies the extra probability. We use an explicit
sufficient bound on the reciprocal of the degree. -/
theorem Law.colour_vacancy (μ : Law Ω) (N : Ω → ℕ) {t D β γ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hγ : γ = β / 10000000000000)
    (ht : 0 ≤ t) (ht' : t ≤ 1 + γ) (hD : 1 / D ≤ β / 1000000000)
    (hmean : μ.mean N ≤ t * (1 + 1 / D))
    (halt : μ.mean N ≤ t * (1 - β / 100 + 1 / D) ∨
      β / 160000000 ≤ μ.prob (fun ω => 2 ≤ N ω)) :
    max (1 - t) γ / 2 ≤ μ.prob (fun ω => N ω = 0) := by
  have herr := mul_le_mul_of_nonneg_left hD ht
  have hbase := μ.vacancy_from_mean N
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rcases halt with hsmall | hgain
  · have hs : 1 - t + t * β / 200 ≤ μ.prob (fun ω => N ω = 0) := by
      linarith only [herr, hsmall, hbase, mul_nonneg ht hβ,
        μ.prob_nonneg (fun ω => 2 ≤ N ω)]
    by_cases h : t ≤ 1 - γ
    · rw [max_eq_left (by linarith only [h] : γ ≤ 1 - t)]
      linarith only [hs, h, hβ, hγ, mul_nonneg ht hβ]
    · have hhalf : 1 / 2 ≤ t := by linarith only [h, hγ, hβ']
      rw [max_eq_right (by linarith only [h] : 1 - t ≤ γ)]
      linarith only [hs, hγ, hβ, ht', mul_le_mul_of_nonneg_right hhalf hβ]
  · have htwo : t ≤ 2 := by linarith only [ht', hγ, hβ']
    have hv : 1 - t + 2 * γ ≤ μ.prob (fun ω => N ω = 0) := by
      linarith only [μ.colour_first_moment N hmean, hgain, hγ, hβ, herr,
        mul_le_mul_of_nonneg_right htwo hβ]
    exact max_le (by linarith only [hv, ht', hγ, hβ]) (by linarith only [hv, ht', hγ, hβ])

/-- Equation (8.1) for the combined vacancy. The covariance estimate
enters through the absolute difference from the product of the marginals. -/
theorem vacancy_product {a b g t ε γ L D : ℝ}
    (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (ha : max (1 - t) γ / 2 ≤ a) (hb : ε / 8 ≤ b)
    (hcov : |g - a * b| ≤ L / D) (hD : L / D ≤ ε * γ / 32) :
    ε * γ / 32 ≤ b * max (1 - t) γ / 4 ∧ b * max (1 - t) γ / 4 ≤ g := by
  have hb₀ : 0 ≤ b := by linarith only [hε, hb]
  have hlow : ε * γ / 32 ≤ b * max (1 - t) γ / 4 := by
    linarith only [mul_le_mul hb (le_max_right (1 - t) γ) hγ hb₀]
  exact ⟨hlow, by linarith only [hlow, mul_le_mul_of_nonneg_right ha hb₀,
    (abs_le.mp hcov).1, hD]⟩

end

end TotalColoring.Selection
