import MultiTotalNext.SelectedTest

/-! The quantitative part bounds in Theorem 5.1. All boundary estimates
subtract retained named incidences from the same degree D. -/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y) (c : Cutoffs N n) (T : P.Tests)

def PartBounds (a : ℝ) : Prop :=
  let Z := P.absorb T
  ∀ i, let S := Z.enlarged G D i
    let retained := fun x => ((G.star (Z.retained G D i) x).card:ℝ)
    (S.card:ℝ) ≤ ((N:ℝ)+2)*D ∧
    (∑ x ∈ S, ((D:ℝ) - retained x)) ≤ 3*rate N n*D^2 ∧
    (Z.tested i → Z.tight i →
      |(S.card:ℝ)-D| ≤ 2*c.ρ*D ∧ (∀ x ∈ S, (1-a)*D ≤ retained x) ∧
      ∀ x ∈ Z.exterior G D, degreeTo G.underlying S x ≤ (1-c.lam)*D) ∧
    (Z.tested i → ¬Z.tight i →
      (49/100:ℝ)*D ≤ S.card ∧ (S.card:ℝ) ≤ (1-c.ρ/2)*D ∧
      (∀ x ∈ Z.exterior G D, G.edgeTo S x ≤ (1-c.θ)*D) ∧
      ∀ x ∈ S, (1-2*c.θ)*D ≤ retained x) ∧
    (¬Z.tested i → ∀ x ∈ S, (1-α (P.data i.val.1).j)*D ≤ retained x)

theorem part_bounds (few : P.cores → Prop) (hG : G.delta ≤ D) (dp : 0 < D) (mu : G.mu ≤ 2)
    {a : ℝ} (cut : 2*c.lam ≤ a) : P.PartBounds c (P.classify c few) a := by
  let T := P.classify c few
  let Z := P.absorb T
  intro i S retained
  refine ⟨P.expanded_size T hG dp (small_rate c) i,P.expanded_budget T hG dp i,?_,
    P.small_control c few hG dp mu i,?_⟩
  · intro test tight
    obtain ⟨size,out⟩ := P.tight_control c few hG dp i test tight
    refine ⟨size,?_,out⟩
    intro x hx
    have low : 1/(n:ℝ) ≤ a := by linarith only [c.loss,c.spread,c.order,cut]
    have scale (s : P.cores) (_ : T.test s) : 2*T.threshold s ≤ a := by
      dsimp only [T,classify]
      split <;> linarith only [cut,c.order,c.spread]
    have deg := P.expanded_degree T hG dp low scale i x hx
    exact deg.trans_eq ((P.absorb T).retained_degree hG dp hx)
  · intro skip x hx
    have deg := P.untested_degree T i skip x hx
    change (1-α (P.data i.val.1).j)*D ≤ ((G.star (Z.retained G D i) x).card:ℝ)
    rw [← Z.retained_degree hG dp hx]
    exact deg

end
end MultiTotal.Graph.Selection
