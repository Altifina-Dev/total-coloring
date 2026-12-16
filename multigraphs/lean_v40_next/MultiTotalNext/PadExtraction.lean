import MultiTotalNext.PadSplit
import MultiTotalNext.DenseCores

/-!
## From Theorem 5.1 to Lemma 7.5

The extraction, incidence labels, matching law and regular factors refer
to one common host. The scale τ in the labels is θ₁γ₁ in the paper.
The split proof works for every fixed positive τ and every dyadic share
with exponent j at least two.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}

theorem original_heavy [Fintype I] (P : Parts I V) (B : G.PadGraphs P N D)
    (small : I → Prop) (τ : ℝ) {x : V} (hx : P.exterior x) (i : I) :
    i ∈ (G.hostClasses P B small).heavy τ D (.inl x) ↔
      (small i ∨ small (P.opposite i)) ∧
        τ * D / 100 ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x := by
  rw [PadClasses.heavy, mem_filter, hostCore_count _ _ _ _ hx]
  simp only [mem_univ, true_and]
  rfl

namespace Extraction

variable [DecidableRel G.underlying.Adj] (X : G.Extraction D n N J α r a β γ)

def smallPart (c : Cutoffs N n) : ↥X.A ⊕ X.later.idx → Prop
  | .inl _ => False
  | .inr i => (X.later.tests c).test i.val.1 ∧ ¬ (X.later.tests c).tight i.val.1

theorem smallPart_iff (c : Cutoffs N n) (i : X.later.idx) :
    X.smallPart c (.inr i) ↔ X.later.few c i.val.1 ∧
      ((X.later.data i.val.1).m : ℝ) < (1 - c.ρ) * D := by
  have rho : 0 ≤ c.ρ :=
    (show 0 ≤ 4 * rate N n by unfold rate; positivity).trans (c.scale.trans c.spread)
  change (_ ∧ _) ∧ ¬ _ ↔ _
  constructor
  · exact fun ⟨⟨few, _⟩, low⟩ => ⟨few, not_le.mp low⟩
  · rintro ⟨few, low⟩
    exact ⟨⟨few, low.le.trans (mul_le_mul_of_nonneg_right (by linarith only [rho])
      (Nat.cast_nonneg D))⟩, not_le.mpr low⟩

def PaddedSplit (c : Cutoffs N n) (τ : ℝ) (j : ℕ) : Prop :=
  let T := X.later.tests c
  let Q := X.later.hostParts T X.bound X.positive X.first
  ∃ B : G.PadGraphs Q N D,
    (∀ i, PadSpec N D (G.padDemand Q N D i) (B i)) ∧
    (∀ v, (G.padHost Q B).deg v = D) ∧ (G.padHost Q B).mu ≤ 2 ∧
    (G.padHost Q B).HostGap D N β ∧ (G.padHost Q B).HostLaw D N ∧
    ∃ lab, (G.hostClasses Q B (X.smallPart c)).Refines τ D lab ∧
      (G.padHost Q B).PadSplit (G.padEmbed Q N D) lab N D j β

end Extraction

/-- A common threshold for the extraction and the entire split, uniform
in the order of the input graph. -/
theorem prepare_factors {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (ht : 0 < θ) (tiny : 100 * r ≤ θ ^ 3 / 100)
    (beta : r ^ 2 ≤ θ) (τ : ℝ) (tp : 0 < τ) (j : ℕ) (hj : 2 ≤ j) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c θ ∧ X.PaddedSplit c τ j := by
  obtain ⟨J, jmin, β, bp, bs, D₁, extract⟩ :=
    theorem_5_1 hn hN α pos c r a γ θ gp rp scale small lam width cost ht tiny beta
  obtain ⟨_, D₂, split⟩ := split_padded τ tp j N hj hN β bp (by linarith only [bs])
  obtain ⟨D₃, large⟩ := exists_nat_ge (2 / β + 2)
  refine ⟨J, jmin, β, bp, bs, max D₁ (max D₂ D₃), ?_⟩
  intro V E _ _ G _ D hd reg mult
  obtain ⟨lo, hi⟩ := max_le_iff.mp hd
  obtain ⟨sp, law⟩ := max_le_iff.mp hi
  obtain ⟨X, all⟩ := extract G D lo reg mult
  obtain ⟨B, pads, regular, mu, gap⟩ := all.2.2.2.2
  have matching := host_law regular mu (Nat.mul_pos hN X.positive) bp
    (large.trans (Nat.cast_le.mpr law)) gap
  obtain ⟨lab, ref, factors⟩ := split D sp G _ B (X.smallPart c) pads regular mu gap
  refine ⟨X, all, B, pads, regular, mu, gap, matching, lab, ref, ?_⟩
  convert factors using 1

end
end MultiTotal.Graph
