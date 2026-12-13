import TotalColoring.Selection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conditional contact weights in Section 8 of the v66 preprint

At fixed history the attempt probabilities in the mean apply only to
eligible paths other than the specified trial. The rows defining Z include
all paths. Passing from the first sum to the second uses nonnegativity.

Each finite law in this file can already be conditional on the specified
trial. Independence is used through a product identity for the other trials.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {V P Ω : Type*}

open scoped Classical in
/-- The trial identifiers can include the round. Use `none` for the
unconditional experiment and `some p` to omit the specified trial. -/
def remaining (s : Finset P) (forced : Option P) : Finset P :=
  s.filter (fun p => some p ≠ forced)

@[simp] theorem omitted (s : Finset P) (p : P) : p ∉ remaining s (some p) := by
  classical
  simp [remaining]

theorem remaining_sum (s full : Finset P) (forced : Option P) (f : P → ℝ)
    (hs : s ⊆ full) (hf : ∀ p ∈ full, 0 ≤ f p) :
    ∑ p ∈ remaining s forced, f p ≤ ∑ p ∈ full, f p := by
  classical
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact hs (mem_filter.mp hp).1
  · exact fun p hp _ => hf p hp

/-- Partner average over the full rows, including leaves. -/
def partner (Y : Finset V) (full : V → V → Finset P)
    (f : P → ℝ) (W g : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ Y, (∑ p ∈ full x y, f p) * (W y / g y)

def barZ (X Y : Finset V) (full : V → V → Finset P)
    (f : P → ℝ) (W g G b weight : V → ℝ) (D : ℝ) : ℝ :=
  (∑ x ∈ X, weight x * (G x / b x) * partner Y full f W g x) / D

/-- The counted mean for a given history. Each eligible trial contributes
at each of its ends in X. A path excluded because of adjacent ends is
absent from `eligible`, even when it belongs to a full row. -/
def attemptMean (X Y : Finset V) (eligible : V → V → Finset P)
    (forced : Option P) (f : P → ℝ) (W g weight : V → ℝ) (D σ : ℝ) : ℝ :=
  ∑ x ∈ X, weight x * ∑ y ∈ Y, ∑ p ∈ remaining (eligible x y) forced,
    2 * σ * f p / (D * g x * g y) * W x * W y

theorem attemptMean_le (X Y : Finset V) (eligible full : V → V → Finset P)
    (forced : Option P) (f : P → ℝ) (W g G b weight : V → ℝ) {D σ L : ℝ}
    (hsub : ∀ x y, eligible x y ⊆ full x y)
    (hf : ∀ p, 0 ≤ f p) (hW : ∀ x, 0 ≤ W x) (hg : ∀ x, 0 < g x)
    (hweight : ∀ x ∈ X, 0 ≤ weight x) (hb : ∀ x ∈ X, 0 < b x)
    (hWG : ∀ x ∈ X, W x ≤ G x) (hgb : ∀ x ∈ X, b x * L / 4 ≤ g x)
    (hD : 0 < D) (hσ : 0 ≤ σ) (hL : 0 < L) :
    attemptMean X Y eligible forced f W g weight D σ ≤
      8 * σ * barZ X Y full f W g G b weight D / L := by
  unfold attemptMean barZ partner
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  apply sum_le_sum
  intro x hx
  have hw := hweight x hx
  have hgx := hg x
  have hbx := hb x hx
  have hwx := hW x
  have inv : W x / g x ≤ 4 * (G x / b x) / L := by
    calc
      W x / g x ≤ G x / g x := div_le_div_of_nonneg_right (hWG x hx) hgx.le
      _ ≤ G x / (b x * L / 4) :=
        div_le_div_of_nonneg_left (hwx.trans (hWG x hx)) (by positivity) (hgb x hx)
      _ = _ := by ring
  apply sum_le_sum
  intro y _
  have hgy := hg y
  have hwy := hW y
  let term (p : P) := weight x * (2 * σ * f p / (D * g x * g y) * W x * W y)
  have ht (p : P) (_ : p ∈ full x y) : 0 ≤ term p := by
    have := hf p
    unfold term
    positivity
  refine le_trans (remaining_sum _ _ forced term (hsub x y) ht) ?_
  apply sum_le_sum
  intro p _
  have := hf p
  let c := weight x * 2 * σ * f p / D * (W y / g y)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    term p = c * (W x / g x) := by unfold term c; ring
    _ ≤ c * (4 * (G x / b x) / L) := mul_le_mul_of_nonneg_left inv hc
    _ = _ := by unfold c; ring

theorem counted_mean {m σ L z B : ℝ}
    (h : m ≤ 8 * σ * z / L) (hz : z ≤ 200 * B) (hσ : 0 ≤ σ) (hL : 0 < L) :
    m ≤ 1600 * B * (σ / L) := by
  calc
    m ≤ 8 * σ * z / L := h
    _ ≤ 8 * σ * (200 * B) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) hL.le
    _ = _ := by ring

/-- This potential gives the integral estimate of the preprint by a
telescoping sum, including increments that cross `1 - γ`. -/
def potential (γ t : ℝ) : ℝ :=
  -Real.log (max (1 - t) γ) + (max (1 - t) γ - (1 - t)) / γ

theorem potential_step {γ t t' : ℝ} (hγ : 0 < γ) (htt : t ≤ t') :
    (t' - t) / max (1 - t) γ ≤ potential γ t' - potential γ t := by
  let u := max (1 - t) γ
  let v := max (1 - t') γ
  have hu : γ ≤ u := le_max_right _ _
  have hu₀ := hγ.trans_le hu
  have hv₀ := hγ.trans_le (le_max_right (1 - t') γ)
  have hlog : (u - v) / u ≤ Real.log u - Real.log v := by
    have h := Real.log_le_sub_one_of_pos (div_pos hv₀ hu₀)
    rw [Real.log_div hv₀.ne' hu₀.ne'] at h
    rw [sub_div, div_self hu₀.ne']
    linarith only [h]
  have hrest : 0 ≤ t' - t - (u - v) := by
    have huv : u ≤ v + (t' - t) := by
      apply max_le
      · linarith [show 1 - t' ≤ v from le_max_left _ _]
      · linarith [show γ ≤ v from le_max_right _ _]
    linarith only [huv]
  calc
    (t' - t) / u = (u - v) / u + (t' - t - (u - v)) / u := by ring
    _ ≤ Real.log u - Real.log v + (t' - t - (u - v)) / γ :=
      add_le_add hlog (div_le_div_of_nonneg_left hrest hγ hu)
    _ = _ := by unfold u v potential; ring

theorem sum_increments (t : ℕ → ℝ) (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hγ' : γ ≤ 1) (hstart : t 0 = 0) (hstep : ∀ i < n, t i ≤ t (i + 1))
    (hstop : t n ≤ 1 + γ) :
    ∑ i ∈ range n, (t (i + 1) - t i) / max (1 - t i) γ ≤ Real.log (1 / γ) + 2 := by
  calc
    _ ≤ ∑ i ∈ range n, (potential γ (t (i + 1)) - potential γ (t i)) :=
      sum_le_sum fun i hi => potential_step hγ (hstep i (mem_range.mp hi))
    _ = potential γ (t n) - potential γ (t 0) := sum_range_sub (fun i => potential γ (t i)) n
    _ ≤ potential γ (1 + γ) - potential γ (t 0) := by
      have h := potential_step hγ hstop
      have h' := div_nonneg (sub_nonneg.mpr hstop) (hγ.le.trans (le_max_right (1 - t n) γ))
      linarith only [h, h']
    _ = _ := by
      unfold potential
      rw [hstart, sub_zero, max_eq_left hγ', max_eq_right (by linarith : 1 - (1 + γ) ≤ γ),
        Real.log_one, one_div, Real.log_inv]
      field_simp
      ring

/-- Chord bound for the exponential, derived from its two endpoint tangents. -/
theorem exp_chord (h : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Real.exp (h * u) ≤ 1 + (Real.exp h - 1) * u := by
  have a : (-(h * u) + 1) * Real.exp (h * u) ≤ 1 := by
    calc
      _ ≤ Real.exp (-(h * u)) * Real.exp (h * u) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have b : (h - h * u + 1) * Real.exp (h * u) ≤ Real.exp h := by
    calc
      _ ≤ Real.exp (h - h * u) * Real.exp (h * u) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left b hu]

def Law.avg (μ : Law Ω) (X : Ω → ℝ) : ℝ := ∑ ω ∈ μ.outcomes, μ.mass ω * X ω

theorem Law.trial_moment (μ : Law Ω) (Y : Ω → ℝ) {w : ℝ} (h : ℝ) (hw : 0 < w)
    (hY : ∀ ω ∈ μ.outcomes, 0 ≤ Y ω ∧ Y ω ≤ 2 * w) :
    μ.avg (fun ω => Real.exp (h * Y ω / (2 * w))) ≤
      Real.exp ((Real.exp h - 1) / (2 * w) * μ.avg Y) := by
  let c := (Real.exp h - 1) / (2 * w)
  calc
    _ ≤ ∑ ω ∈ μ.outcomes, (μ.mass ω + c * (μ.mass ω * Y ω)) := by
      apply sum_le_sum
      intro ω hω
      have hw' : 0 < 2 * w := by positivity
      have hy := exp_chord h (div_nonneg (hY ω hω).1 hw'.le)
        ((div_le_iff₀ hw').mpr (by simpa using (hY ω hω).2))
      rw [← mul_div_assoc] at hy
      calc
        _ ≤ μ.mass ω * (1 + (Real.exp h - 1) * (Y ω / (2 * w))) :=
          mul_le_mul_of_nonneg_left hy (μ.nonneg ω hω)
        _ = _ := by unfold c; ring
    _ = c * μ.avg Y + 1 := by rw [sum_add_distrib, μ.total, ← mul_sum]; exact add_comm _ _
    _ ≤ _ := Real.add_one_le_exp _

/-- Exponential moment of one counted round at a fixed history. The
identity `indep` is the use of conditional independence, restricted to the
remaining trials. In an uncounted round set every contribution to zero. -/
theorem Law.round_moment (μ : Law Ω) (s : Finset P) (forced : Option P)
    (Y : P → Ω → ℝ) {h w M : ℝ} (hh : 0 ≤ h) (hw : 0 < w)
    (hY : ∀ p ∈ remaining s forced, ∀ ω ∈ μ.outcomes, 0 ≤ Y p ω ∧ Y p ω ≤ 2 * w)
    (indep : μ.avg (fun ω => Real.exp (h * (∑ p ∈ remaining s forced, Y p ω) / (2 * w))) =
      ∏ p ∈ remaining s forced, μ.avg (fun ω => Real.exp (h * Y p ω / (2 * w))))
    (hmean : ∑ p ∈ remaining s forced, μ.avg (Y p) ≤ M) :
    μ.avg (fun ω => Real.exp (h * (∑ p ∈ remaining s forced, Y p ω) / (2 * w))) ≤
      Real.exp ((Real.exp h - 1) / (2 * w) * M) := by
  classical
  let c := (Real.exp h - 1) / (2 * w)
  let A (p : P) := μ.avg (fun ω => Real.exp (h * Y p ω / (2 * w)))
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hh)) (by positivity)
  have hA (p : P) : 0 ≤ A p := sum_nonneg fun ω hω =>
    mul_nonneg (μ.nonneg ω hω) (Real.exp_pos _).le
  have hp (u : Finset P) (hu : u ⊆ remaining s forced) :
      ∏ p ∈ u, A p ≤ Real.exp (c * ∑ p ∈ u, μ.avg (Y p)) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert p u hpu ih =>
      rw [prod_insert hpu, sum_insert hpu, mul_add, Real.exp_add]
      have h₁ := μ.trial_moment (Y p) h hw (hY p (hu (mem_insert_self _ _)))
      have h₂ := ih (fun z hz => hu (mem_insert_of_mem hz))
      exact mul_le_mul h₁ h₂ (prod_nonneg fun z _ => hA z) (Real.exp_pos _).le
  rw [indep]
  exact (hp _ (Subset.refl _)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean hc))

/-- Total X through n rounds. A trial identifier includes its round.
The specified trial is removed before every sum and every factorization.
Use zero contributions at histories where the round is uncounted. -/
def tally (s : ℕ → Finset P) (forced : Option P) (Y : ℕ → P → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, ∑ p ∈ remaining (s i) forced, Y i p ω

/-- If the trial identifier occurs in at most its own round, omitting it
from the tally costs at most one path's two endpoint weights. This also
covers a forced trial outside the colour of interest. -/
theorem tally_add_forced (s : ℕ → Finset P) (Y : ℕ → P → Ω → ℝ)
    (n j : ℕ) (p : P) (ω : Ω) {w : ℝ} (hw : 0 ≤ w) (hj : j < n)
    (unique : ∀ i < n, p ∈ s i → i = j)
    (hy : p ∈ s j → Y j p ω ≤ 2 * w) :
    tally s none Y n ω ≤ tally s (some p) Y n ω + 2 * w := by
  classical
  have hc : ∑ i ∈ range n, (if i = j then 2 * w else 0) = 2 * w := by
    simp [hj]
  unfold tally
  rw [← hc, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have ha : remaining (s i) none = s i := by ext z; simp [remaining]
  have hb : remaining (s i) (some p) = (s i).erase p := by
    ext z
    simp [remaining, and_comm]
  rw [ha, hb]
  by_cases hp : p ∈ s i
  · have hij := unique i (mem_range.mp hi) hp
    subst i
    simp only [↓reduceIte]
    have hsplit : Y j p ω + ∑ z ∈ (s j).erase p, Y j z ω = ∑ z ∈ s j, Y j z ω :=
      add_sum_erase (s j) (fun z => Y j z ω) hp
    linarith only [hsplit, hy hp]
  · rw [erase_eq_of_notMem hp]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · simp

/-- Iterate over finite history laws. For each outcome `ω`, `K i ω` is
the law given its history before round i, with the forced trial already
conditioned on. The hypotheses give the averaging identity and constancy
of the previous sum on each history. -/
theorem Law.tally_moment (μ : Law Ω) (s : ℕ → Finset P) (forced : Option P)
    (Y : ℕ → P → Ω → ℝ) (K : ℕ → Ω → Law Ω) (M : ℕ → ℝ)
    {h w : ℝ} (hh : 0 ≤ h) (hw : 0 < w) (n : ℕ)
    (tower : ∀ i < n, ∀ F : Ω → ℝ, μ.avg F = μ.avg (fun ω => (K i ω).avg F))
    (past : ∀ i < n, ∀ ω ∈ μ.outcomes, ∀ z ∈ (K i ω).outcomes,
      tally s forced Y i z = tally s forced Y i ω)
    (hY : ∀ i < n, ∀ ω ∈ μ.outcomes, ∀ p ∈ remaining (s i) forced,
      ∀ z ∈ (K i ω).outcomes, 0 ≤ Y i p z ∧ Y i p z ≤ 2 * w)
    (indep : ∀ i < n, ∀ ω ∈ μ.outcomes,
      (K i ω).avg (fun z =>
        Real.exp (h * (∑ p ∈ remaining (s i) forced, Y i p z) / (2 * w))) =
        ∏ p ∈ remaining (s i) forced, (K i ω).avg (fun z => Real.exp (h * Y i p z / (2 * w))))
    (hmean : ∀ i < n, ∀ ω ∈ μ.outcomes,
      ∑ p ∈ remaining (s i) forced, (K i ω).avg (Y i p) ≤ M i) :
    μ.avg (fun ω => Real.exp (h * tally s forced Y n ω / (2 * w))) ≤
      Real.exp ((Real.exp h - 1) / (2 * w) * ∑ i ∈ range n, M i) := by
  let F (i : ℕ) (ω : Ω) := Real.exp (h * tally s forced Y i ω / (2 * w))
  let c := (Real.exp h - 1) / (2 * w)
  have step (i : ℕ) (hi : i < n) :
      μ.avg (F (i + 1)) ≤ μ.avg (F i) * Real.exp (c * M i) := by
    rw [tower i hi (F (i + 1))]
    unfold avg
    rw [sum_mul]
    apply sum_le_sum
    intro ω hω
    let B (z : Ω) := Real.exp (h * (∑ p ∈ remaining (s i) forced, Y i p z) / (2 * w))
    have heq : ∑ z ∈ (K i ω).outcomes, (K i ω).mass z * F (i + 1) z =
        F i ω * (K i ω).avg B := by
      unfold avg
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      have hsplit : tally s forced Y (i + 1) z =
          tally s forced Y i ω + ∑ p ∈ remaining (s i) forced, Y i p z := by
        rw [← past i hi ω hω z hz]
        exact sum_range_succ _ _
      unfold F B
      rw [hsplit, mul_add, add_div, Real.exp_add]
      ring
    dsimp only
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((K i ω).round_moment (s i) forced (Y i) hh hw (hY i hi ω hω)
        (indep i hi ω hω) (hmean i hi ω hω))
      (mul_nonneg (μ.nonneg ω hω) (Real.exp_pos _).le)
  suffices ∀ k ≤ n, μ.avg (F k) ≤ Real.exp (c * ∑ i ∈ range k, M i) from this n le_rfl
  intro k hk
  induction k with
  | zero => simp [avg, F, tally, μ.total]
  | succ k ih =>
    rw [sum_range_succ, mul_add, Real.exp_add]
    exact (step k hk).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le)

/-- Markov's inequality for the exponential, with the constants in
Section 8. The moment input can come from `Law.tally_moment`. -/
theorem Law.tally_tail (μ : Law Ω) (X : Ω → ℝ) {h w ν m : ℝ}
    (hw : 0 < w) (hν : 0 < ν) (hm : 0 < m)
    (hh : h = Real.log (ν / (16 * m))) (hhalf : 1 / 2 ≤ h)
    (hmgf : μ.avg (fun ω => Real.exp (h * X ω / (2 * w))) ≤
      Real.exp ((Real.exp h - 1) / (2 * w) * m)) :
    μ.prob (fun ω => ν / 4 < X ω) ≤ Real.exp (-(h * ν) / (16 * w)) := by
  classical
  have hm' : Real.exp h = ν / (16 * m) := by rw [hh, Real.exp_log (by positivity)]
  have he : (Real.exp h - 1) / (2 * w) * m ≤ ν / (32 * w) := by
    rw [hm']
    field_simp
    linarith
  have hp : μ.prob (fun ω => ν / 4 < X ω) * Real.exp (h * ν / (8 * w)) ≤
      μ.avg (fun ω => Real.exp (h * X ω / (2 * w))) := by
    unfold prob avg
    rw [sum_mul]
    apply sum_le_sum
    intro ω hω
    split
    · rename_i hX
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg ω hω)
      apply Real.exp_le_exp.mpr
      field_simp
      linarith only [hX]
    · rw [zero_mul]
      exact mul_nonneg (μ.nonneg ω hω) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (ν / (32 * w) - h * ν / (8 * w)) := by
      rw [Real.exp_sub]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (hp.trans (hmgf.trans (Real.exp_le_exp.mpr he)))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      field_simp
      linarith only [hhalf]

/-- A union bound over the exceptional histories and the large-X event. -/
theorem Law.union_rounds (μ : Law Ω) (n : ℕ) (E F : Ω → Prop) (bad : ℕ → Ω → Prop)
    (cover : ∀ ω, E ω → F ω ∨ ∃ i < n, bad i ω) :
    μ.prob E ≤ μ.prob F + ∑ i ∈ range n, μ.prob (bad i) := by
  classical
  unfold prob
  rw [sum_comm (s := range n), ← sum_add_distrib]
  apply sum_le_sum
  intro ω hω
  have hn (i : ℕ) : 0 ≤ (if bad i ω then μ.mass ω else 0) := by
    split
    · exact μ.nonneg ω hω
    · exact le_rfl
  have hsum := sum_nonneg (s := range n) (fun i _ => hn i)
  have hF : 0 ≤ (if F ω then μ.mass ω else 0) := by
    split
    · exact μ.nonneg ω hω
    · exact le_rfl
  by_cases he : E ω
  · simp only [he, ite_true]
    rcases cover ω he with hf | ⟨i, hi, hbad⟩
    · simp only [hf, ite_true, le_add_iff_nonneg_right, hsum]
    · have h := single_le_sum (f := fun i => if bad i ω then μ.mass ω else 0)
        (fun i _ => hn i) (mem_range.mpr hi)
      simp only [hbad, ite_true] at h
      exact h.trans (le_add_of_nonneg_left hF)
  · simp only [he, ite_false]
    exact add_nonneg hF hsum

/-- Add back the specified trial at cost at most two endpoint weights.
Here B represents the square root of β, and the per-round error can be
taken to be `λ₈ * τ₁ * w`. -/
theorem Law.contact_tail (μ : Law Ω) (n : ℕ) (X L : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    {w ν h B err : ℝ} (hsmall : 2 * w ≤ ν / 4)
    (hcost : ∀ ω, (∀ i < n, Z i ω ≤ 200 * B) → L ω ≤ X ω + 2 * w)
    (hX : μ.prob (fun ω => ν / 4 < X ω) ≤ Real.exp (-(h * ν) / (16 * w)))
    (hbad : ∀ i < n, μ.prob (fun ω => 200 * B < Z i ω) ≤ err) :
    μ.prob (fun ω => ν / 2 < L ω) ≤ Real.exp (-(h * ν) / (16 * w)) + n * err := by
  refine le_trans (μ.union_rounds n _ (fun ω => ν / 4 < X ω)
    (fun i ω => 200 * B < Z i ω) ?_) (add_le_add hX ?_)
  · intro ω hω
    by_cases h : ν / 4 < X ω
    · exact Or.inl h
    right
    by_contra hb
    have ht : ∀ i < n, Z i ω ≤ 200 * B := fun i hi =>
      le_of_not_gt fun h' => hb ⟨i, hi, h'⟩
    linarith only [hcost ω ht, hsmall, hω, h]
  · calc
      _ ≤ ∑ _ ∈ range n, err := sum_le_sum fun i hi => hbad i (mem_range.mp hi)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Uniform control of the exponential term at smaller contact weights.
This comparison uses only the tangent bound, without a derivative. -/
theorem uniform_exponential {a w θ : ℝ} (hw : 0 < w) (hθ : w ≤ θ) (ha : θ ≤ a) :
    Real.exp (-a / w) / w ≤ Real.exp (-a / θ) / θ := by
  have hθ₀ := hw.trans_le hθ
  have ht : θ / w ≤ Real.exp (-a / θ - -a / w) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hθ)]
  rw [Real.exp_sub] at ht
  have hu := (div_le_div_iff₀ hw (Real.exp_pos _)).mp ht
  exact (div_le_div_iff₀ hw hθ₀).mpr (by linarith only [hu])

/-- The final linear-in-weight estimate from the two numerical budgets.
The small-parameter choices ensuring them are separate hypotheses. -/
theorem contact_linear_bound {p h ν w θ R err ε Λ : ℝ}
    (hw : 0 < w) (hθ : w ≤ θ) (ha : θ ≤ h * ν / 16)
    (htail : p ≤ Real.exp (-(h * ν) / (16 * w)) + R * err)
    (hexp : Real.exp (-(h * ν) / (16 * θ)) / θ ≤ ε / (200 * Λ))
    (herr : R * err ≤ ε * w / (200 * Λ)) :
    p ≤ ε * w / (100 * Λ) := by
  have hcomp := uniform_exponential hw hθ ha
  have he : Real.exp (-(h * ν) / (16 * w)) / w ≤ ε / (200 * Λ) := by
    apply le_trans _ hexp
    have hid (z : ℝ) : -(h * ν) / (16 * z) = -(h * ν / 16) / z := by ring
    rw [hid, hid]
    exact hcomp
  calc
    p ≤ ε / (200 * Λ) * w + ε * w / (200 * Λ) :=
      htail.trans (add_le_add ((div_le_iff₀ hw).mp he) herr)
    _ = _ := by ring

end

end TotalColoring.Selection
