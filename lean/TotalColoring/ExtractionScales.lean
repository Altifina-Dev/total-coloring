import TotalColoring.ExtractionTrim
import Mathlib.Analysis.Real.Sqrt

/-!
# The double-cover cut with the thresholds of Section 4

The initial square root of the density deficit is `r`. The hypotheses on
`K` express that it is the integer part of `6L`. The threshold separation
pays simultaneously for the degree losses and for retaining at least half
of every large-cut bound after trimming.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

/-- The hierarchy of Lemma `fd:double`, with the separation inequality
multiplied by its positive denominator. -/
structure Hierarchy (L : ℝ) (σ : ℕ → ℝ) (K : ℕ) : Prop where
  scale : 1 ≤ L
  size : (K : ℝ) ≤ 6 * L
  limit : 6 * L < K + 1
  zero : σ 0 = 0
  positive : ∀ t, 1 ≤ t → t ≤ K → 0 < σ t
  cap : ∀ t, 1 ≤ t → t ≤ K → σ t ≤ 1 / 10
  separated : ∀ t, 2 ≤ t → t ≤ K → 1100000 * L ^ 4 * σ (t - 1) ≤ σ t ^ 2

variable {L r : ℝ} {K t d : ℕ} {σ : ℕ → ℝ}

/-- The additional loss at the chosen stage. -/
def lossAt (L : ℝ) (σ : ℕ → ℝ) (t : ℕ) := 505 * L ^ 2 * Real.sqrt (σ (t - 1))

/-- The allowance for neighbors outside the cell, before multiplication by `d`. -/
def threshold (σ : ℕ → ℝ) (t : ℕ) := 231 / 200 * Real.sqrt (σ (t - 1))

namespace Hierarchy

variable (h : Hierarchy L σ K)

include h

theorem prev (ht : 1 ≤ t) (hk : t ≤ K) : 0 ≤ σ (t - 1) := by
  by_cases h1 : t = 1
  · simp [h1, h.zero]
  · exact (h.positive _ (by omega) (by omega)).le

theorem loss_bound (ht : 1 ≤ t) (hk : t ≤ K) : 2 * lossAt L σ t ≤ σ t := by
  by_cases h1 : t = 1
  · simpa [lossAt, h1, h.zero] using (h.positive t ht hk).le
  have sq : (2 * lossAt L σ t) ^ 2 ≤ σ t ^ 2 := by
    unfold lossAt
    calc
      _ = 1020100 * L ^ 4 * Real.sqrt (σ (t - 1)) ^ 2 := by ring
      _ ≤ _ := by
        rw [Real.sq_sqrt (h.prev ht hk)]
        have nonneg := mul_nonneg (show 0 ≤ L ^ 4 by positivity) (h.prev ht hk)
        linarith only [nonneg, h.separated t (by omega) hk]
  exact le_of_sq_le_sq sq (h.positive t ht hk).le

theorem prev_bound (ht : 1 ≤ t) (hk : t ≤ K) :
    1010 * L ^ 2 * σ (t - 1) ≤ σ t := by
  have one : σ (t - 1) ≤ 1 := by
    by_cases h1 : t = 1
    · simp [h1, h.zero]
    · linarith only [h.cap (t - 1) (by omega) (by omega)]
  have sq : σ (t - 1) ≤ Real.sqrt (σ (t - 1)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (h.prev ht hk)]
    nlinarith only [mul_le_mul_of_nonneg_left one (h.prev ht hk)]
  have bound := h.loss_bound ht hk
  unfold lossAt at bound
  linarith only [bound, mul_le_mul_of_nonneg_left sq (sq_nonneg L)]

theorem scales : CutScales σ K := by
  refine ⟨h.zero, h.positive, h.cap, ?_⟩
  intro i hi hk
  have mul := mul_le_mul_of_nonneg_right (show 1 ≤ L ^ 2 by nlinarith only [h.scale]) (h.prev hi hk)
  linarith only [mul, h.prev_bound hi hk, h.prev hi hk]

theorem tiny (ht : 1 ≤ t) (hk : t ≤ K) : 24 * t * σ (t - 1) < 1 := by
  have ht' : (t : ℝ) ≤ K := by exact_mod_cast hk
  have scale : (t : ℝ) ≤ 6 * L ^ 2 := by nlinarith only [ht', h.size, h.scale]
  linarith only [mul_le_mul_of_nonneg_right scale (h.prev ht hk), h.prev_bound ht hk,
    h.cap t ht hk, h.prev ht hk]

theorem cost (ht : 1 ≤ t) (hk : t ≤ K) : spent σ t ≤ threshold σ t ^ 2 := by
  rw [threshold, mul_pow, Real.sq_sqrt (h.prev ht hk)]
  linarith only [h.scales.spent_le ht (by omega), h.prev ht hk]

theorem allowance (ht : 1 ≤ t) (hk : t ≤ K) :
    (12 * (t : ℝ) ^ 2 + 5) * threshold σ t ≤ lossAt L σ t := by
  have ht' : (t : ℝ) ≤ K := by exact_mod_cast hk
  have sq := pow_le_pow_left₀ (show 0 ≤ (t : ℝ) by positivity) (ht'.trans h.size) 2
  have bound : (12 * (t : ℝ) ^ 2 + 5) * (231 / 200) ≤ 505 * L ^ 2 := by
    nlinarith only [sq, h.scale]
  rw [threshold, lossAt, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)

end Hierarchy

/-- The total degree error in the paper, including the first deletion. -/
def errorAt (L r : ℝ) (σ : ℕ → ℝ) (t : ℕ) := 2 * L * r + lossAt L σ t

theorem Hierarchy.error_bound (h : Hierarchy L σ K) (small : L * r ≤ 1 / 40)
    (ht : 1 ≤ t) (hk : t ≤ K) : errorAt L r σ t ≤ 1 / 10 := by
  unfold errorAt
  linarith only [small, h.loss_bound ht hk, h.cap t ht hk]

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem Cells.trim_stage {P : Finset (Finset V)} {p : Finset V → Finset V}
    (h : Cells G d (spent σ t * d ^ 2) P) (f : V ≃ V)
    (partners : Partners f d (spent σ t * d ^ 2) P p) (inv : Function.Involutive f)
    (hd : 0 < d) (scales : Hierarchy L σ K) (ht : 1 ≤ t) (hk : t ≤ K) (count : P.card = t)
    (low : ∀ x, (1 - 2 * L * r) * d ≤ G.degree x) (cap : ∀ x, G.degree x ≤ d)
    (robust : ∀ X ∈ P, RobustCut G d (σ t * d ^ 2) X) :
    ∃ D : Finset V, (D.card : ℝ) ≤ lossAt L σ t * d ∧
      (∀ X ∈ P, ∃ x ∈ X, x ∉ D) ∧
      Clean G f P p D d ((1 - errorAt L r σ t) * d) (σ t / 2 * d ^ 2) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let a := threshold σ t
  have na : 0 ≤ a := by unfold a threshold; positivity
  have budget : (12 * (t : ℝ) ^ 2 + 5) * a ≤ lossAt L σ t := scales.allowance ht hk
  have err := scales.loss_bound ht hk
  have bound : lossAt L σ t ≤ 1 / 20 := by linarith only [err, scales.cap t ht hk]
  have small : a ≤ 1 := by
    linarith only [budget, bound, mul_nonneg (sq_nonneg (t : ℝ)) na]
  have cost : spent σ t * d ^ 2 ≤ (a * d) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (scales.cost ht hk) (sq_nonneg _)
  obtain ⟨D, size, clean⟩ := h.trim G f partners inv hd (mul_nonneg na hd'.le)
    (mul_le_of_le_one_left hd'.le small) cost low cap robust
  rw [count] at size
  have total : (D.card : ℝ) + a * d ≤ lossAt L σ t * d := by
    linarith only [size, mul_le_mul_of_nonneg_right budget hd'.le]
  have loss : (D.card : ℝ) ≤ lossAt L σ t * d := by
    linarith only [total, mul_nonneg na hd'.le]
  refine ⟨D, loss, ?_, clean.weaken G f ?_ ?_⟩
  · intro X hx
    by_contra hn
    have sub : X ⊆ D := fun x xin => by
      by_contra no
      exact hn ⟨x, xin, no⟩
    have le : (X.card : ℝ) ≤ D.card := by exact_mod_cast card_le_card sub
    linarith only [hd', le, h.size X hx, loss, mul_le_mul_of_nonneg_right bound hd'.le]
  · unfold errorAt
    linarith only [total]
  · linarith only [mul_le_mul_of_nonneg_right loss hd'.le,
      mul_le_mul_of_nonneg_right err (sq_nonneg (d : ℝ))]

/-- A trimmed partition of the double cover of a graph. The original cells
index the surviving sets `X ∖ D`, so the involution remains available. -/
structure CleanCover (d : ℕ) (L r : ℝ) (σ : ℕ → ℝ) (t : ℕ) where
  P : Finset (Finset (V ⊕ V))
  p : Finset (V ⊕ V) → Finset (V ⊕ V)
  D : Finset (V ⊕ V)
  count : P.card = t
  cells : Cells G.bipartiteDoubleCover d (spent σ t * d ^ 2) P
  partners : Partners (Equiv.sumComm V V) d (spent σ t * d ^ 2) P p
  deleted : (D.card : ℝ) ≤ lossAt L σ t * d
  nonempty : ∀ X ∈ P, ∃ x ∈ X, x ∉ D
  clean : Clean G.bipartiteDoubleCover (Equiv.sumComm V V) P p D d
    ((1 - errorAt L r σ t) * d) (σ t / 2 * d ^ 2)

/-- The double-cover argument through trimming, starting from the original
density, order and degree hypotheses. The walk counts are a separate step. -/
theorem dense_clean_partition [Nonempty V] (hd : 0 < d) (hr : 0 < r)
    (small : L * r ≤ 1 / 40) (cap : ∀ x, G.degree x ≤ d)
    (order : (Fintype.card V : ℝ) ≤ L * d)
    (dense : (1 - r ^ 2) * d * Fintype.card V ≤ 2 * (G.edgeFinset.card : ℝ))
    (scales : Hierarchy L σ K) :
    ∃ S : Finset V, Trimmed G d L r S ∧ ∃ t, 1 ≤ t ∧ t ≤ K ∧
      errorAt L r σ t ≤ 1 / 10 ∧ Nonempty (CleanCover (G.induce (S : Set V)) d L r σ t) := by
  obtain ⟨S, trim, i, P, hi, hk, count, cells, robust, p, partners⟩ :=
    dense_mirror_partition G hd scales.scale hr small cap order dense scales.scales scales.limit
      (fun _ ht ht' => scales.tiny ht ht')
  let H := G.induce (S : Set V)
  have low (x : S ⊕ S) : (1 - 2 * L * r) * d ≤ H.bipartiteDoubleCover.degree x := by
    rw [double_degree]
    exact trim.lower _
  have top (x : S ⊕ S) : H.bipartiteDoubleCover.degree x ≤ d := by
    rw [double_degree]
    exact trim.upper _
  have inv : Function.Involutive (Equiv.sumComm S S) := by rintro (x | x) <;> rfl
  obtain ⟨D, size, alive, clean⟩ :=
    cells.trim_stage _ _ partners inv hd scales hi hk count low top robust
  exact ⟨S, trim, i, hi, hk, scales.error_bound small hi hk,
    ⟨⟨P, p, D, count, cells, partners, size, alive, clean⟩⟩⟩

end

end TotalColoring.Extraction
