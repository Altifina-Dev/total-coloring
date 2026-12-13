import TotalColoring.SelectionRecordPolicy

/-!
# Opening and covariance estimates for the calibrated graph experiment

The two endpoints determine the vacancy tests. The table exists
before the estimates are invoked. When the prefix satisfies the
inductive vacancy lower bound, it has the stated unclipped trial rates
and both covariance bounds from Section 8.
-/

namespace TotalColoring.Selection.Incidence

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  {R n : ℕ} (I : Incidence P V C) (Y : Finset V) (hc : I.closedOn Y)
  (a b : P → V) (ends : ∀ p, I.ends p = {a p, b p})

def watch (p : P) (x : V) :=
  if x ∈ Y then I.observed x (I.colour p) else ∅

include ends in
theorem endpoints_split (p q : P) :
    q ∈ I.testedAt Y p ↔ q ∈ I.watch Y p (a p) ∨ q ∈ I.watch Y p (b p) := by
  have hw (v : V) : q ∈ I.watch Y p v ↔ v ∈ Y ∧ q ∈ I.observed v (I.colour p) := by
    by_cases h : v ∈ Y <;> simp [watch, h]
  rw [hw, hw]
  unfold testedAt
  rw [mem_biUnion]
  constructor
  · rintro ⟨v, hv, hq⟩
    obtain ⟨he, hy⟩ := mem_inter.mp hv
    rw [ends, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨hy, hq⟩
    · exact Or.inr ⟨hy, hq⟩
  · rintro (⟨hy, hq⟩ | ⟨hy, hq⟩)
    · exact ⟨a p, mem_inter.mpr ⟨by simp [ends], hy⟩, hq⟩
    · exact ⟨b p, mem_inter.mpr ⟨by simp [ends], hy⟩, hq⟩

def policy (Δ : ℝ) (σ : Fin R → ℝ) (f : P → ℝ) : Policy P R where
  tests := I.tests Y hc
  left p := I.watch Y p (a p)
  right p := I.watch Y p (b p)
  split_test := I.endpoints_split Y a b ends
  degree := Δ
  sigma := σ
  weight := f

variable {ε γ Δ : ℝ} {σ : Fin R → ℝ} {f : P → ℝ}

/-- The inductive vacancy lower bound only concerns real vertices. -/
def lowerBefore (B : BitTable P R) (n : ℕ) (ε γ : ℝ) : Prop :=
  ∀ i ∈ earlier R n, ∀ x ∈ Y, ∀ c,
    ε * γ / 32 ≤ B.source.law.prob (((I.tests Y hc).schedule R R).vacant i.val (I.observed x c))

theorem watch_lower (B : BitTable P R) (hprev : I.lowerBefore Y hc B n ε γ)
    (hsmall : ε * γ ≤ 1) (p : P) (v : V) (i : Fin R) (hi : i ∈ earlier R n) :
    ε * γ / 32 ≤ B.source.law.prob
      (((I.tests Y hc).schedule R R).vacant i.val (I.watch Y p v)) := by
  by_cases hv : v ∈ Y
  · simpa only [watch, ite_eq_left hv] using hprev i hi v hv (I.colour p)
  · have he : ((I.tests Y hc).schedule R R).vacant i.val (I.watch Y p v) =
        (fun _ => True) := by
      funext x
      simp [Schedule.vacant, watch, hv]
    rw [he, Law.prob_true]
    linarith only [hsmall]

/-- On any prescribed prefix these hypotheses remove trial clipping.
The same table works at every prefix. -/
def prefix_of_calibrated {B : BitTable P R}
    (hB : (I.policy Y hc a b ends Δ σ f).recipe.calibrated B)
    (hε : 0 < ε) (hγ : 0 < γ) (hsmall : ε * γ ≤ 1) (hΔ : lambdaBeta ε γ ≤ Δ)
    (hσ : ∀ i ∈ earlier R n, 0 ≤ σ i ∧ σ i ≤ 1)
    (hsum : ∑ i ∈ earlier R n, σ i ≤ 2) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (hprev : I.lowerBefore Y hc B n ε γ) :
    B.Prefix n Δ ε γ σ f :=
  (I.policy Y hc a b ends Δ σ f).prefixData hB hε hγ hΔ hσ hsum hf
    (fun p i hi => I.watch_lower Y hc B hprev hsmall p (a p) i hi)
    (fun p i hi => I.watch_lower Y hc B hprev hsmall p (b p) i hi)

/-- Opening and covariance at time n. No assumptions on the rates
after n are used and the inequalities hold on the full run space. -/
theorem calibrated_covariance [Fintype C] {B : BitTable P R}
    (hB : (I.policy Y hc a b ends Δ σ f).recipe.calibrated B)
    (hn : n ≤ R) (hε : 0 < ε) (hγ : 0 < γ) (hsmall : ε * γ ≤ 1)
    (hΔ : lambdaBeta ε γ ≤ Δ) (hΔ₂ : 2 ≤ Δ) (hr : (Fintype.card C : ℝ) ≤ Δ)
    (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (hrefl : ∀ y ∈ Y, y ∈ I.closed y)
    (hσ : ∀ i ∈ earlier R n, 0 ≤ σ i ∧ σ i ≤ 1)
    (hsum : ∑ i ∈ earlier R n, σ i ≤ 2)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (hrow : ∀ x c, ∑ p ∈ I.row x c, f p ≤ 1)
    (hprev : I.lowerBefore Y hc B n ε γ) (x : V) (c : C) :
    let T := I.tests Y hc
    let S := T.schedule R R
    let W := fun y => S.vacant n (I.observed y c)
    let μ := B.source.law
    let L := lambdaSeven R (lambdaBeta ε γ)
    (∀ p, B.source.openRate (T.schedule R n) p ≤ lambdaBeta ε γ * f p / Δ) ∧
    |μ.prob (W x) - μ.prob (S.vacant n (I.incident x)) * μ.prob (S.vacant n (I.nearby x c))| ≤
      L / Δ ∧
    ∑ y ∈ Y, |μ.prob (fun z => W x z ∧ W y z) - μ.prob (W x) * μ.prob (W y)| ≤
      3 * L * Δ := by
  let data := I.prefix_of_calibrated Y hc a b ends hB hε hγ hsmall hΔ hσ hsum hf hprev
  exact ⟨B.prefix_open _ data hε hγ (by linarith),
    I.prefix_covariance Y hc B hn data hε hγ hsmall hΔ₂ hr hclosed hrow hrefl x c⟩

end

end TotalColoring.Selection.Incidence
