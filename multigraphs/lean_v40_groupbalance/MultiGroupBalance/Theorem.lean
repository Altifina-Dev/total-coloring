import MultiGroupBalance.Ordinary
import MultiGroupBalance.Watch
import MultiGroupBalance.Scale

/-! Lemma 14.6. A single recoloring of the given union after the
bipartite padding vertices are removed. Tests are stated for every
part satisfying the corresponding hypotheses of Proposition 14.3. -/

namespace MultiTotal.GroupBalance

open Finset Graph
open scoped Classical
noncomputable section

variable {V E Z : Type} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V]
  (H : Graph V Z) {G : Graph V E} (U : Finset V) (L : Finset (Finset V))
  {d N r : ℕ} {γ η a : ℝ} (A : G.Painting (Fin r)) (F : PairedParts V) (w : V → V → ℝ)

structure Balanced (d : ℕ) (γ η a : ℝ) (B : G.Painting (Fin r)) : Prop where
  fixed : ∀ x, B.freeCount x = A.freeCount x
  totals : ∀ S D, (∑ i, count B S D i) = ∑ i, count A S D i
  spread : B.Distributed U w (watch H U L) d
  parts : F.Balanced B
  size : ∀ S D i, count B S D i ≤ S.card
  single : ∀ (S : Finset V) (D : Finset E) (m : ℕ), S.card % 2 = m % 2 → (∀ e ∉ D, G.a e ∈ S ↔ G.b e ∈ S) →
    (∑ x ∈ S, (A.freeCount x:ℝ)) ≤ 1.4*m → ((wrong B S D m).card:ℝ) ≤ 1.4*m
  pair : ∀ S ∈ F.parts, ∀ R, F.mate S = R → ∀ D, Across G S R D → Disjoint S R →
    ∀ m : ℕ, |∑ i, signed A S R D i| ≤ 5*a*d →
    (∑ x ∈ S, (A.freeCount x:ℝ)) + (∑ x ∈ R, (A.freeCount x:ℝ)) ≤ 2.9*m →
    (∀ i, |signed B S R D i| ≤ 2) ∧ (∑ i, |signed B S R D i|) ≤ min (r:ℝ) (2.9*m) ∧
      |∑ i, signed B S R D i| ≤ 5*a*d
  padding : ∀ S R, R ∈ L → ∀ D, Across G S R D → Disjoint S R →
    (∀ e ∈ D, ∀ x ∈ R, ¬ G.Inc x e) → ∀ β : ℝ, (S.card:ℝ) ≤ R.card + β*d + 2 →
    ∀ i, (count B S D i:ℝ) ≤ β*d + 3 * 10^8 * (d:ℝ)^((1:ℝ)/3)
  boundary : ∀ S ∈ F.parts, ∀ β : ℝ, (∑ i, (A.coverage S i:ℝ)) ≤ β*(d:ℝ)^2 →
    ∀ i, (B.coverage S i:ℝ) ≤ 2 + β*(d:ℝ)^2/r
  ungrouped : ∀ S ∈ F.parts, ∀ R, F.mate S = R →
    |∑ i, score A S R i| ≤ 4*η*d/γ + 4*(d:ℝ)^((4:ℝ)/5) →
    (∀ i, |score B S R i| ≤ 2) ∧ (∑ i, |score B S R i|) ≤ r ∧
      |∑ i, score B S R i| ≤ 4*η*d/γ + 4*(d:ℝ)^((4:ℝ)/5)

theorem lemma_14_6 (out : ∀ x ∈ U, ∀ S ∈ F.blocks, x ∉ S)
    (half : d ≤ 2*r) (inside : ∀ S ∈ L, S ⊆ U)
    (host : ∀ x ∈ U, H.deg x ≤ d) (sep : (L : Set (Finset V)).PairwiseDisjoint id)
    (sides : ∀ S ∈ L, (∑ x ∈ S, (A.freeCount x : ℝ)) ≤ (1100+4100/γ)*d)
    (near : ∀ y, (∑ x ∈ neighbors H U y, (A.freeCount x : ℝ)) ≤ (100+100/γ)*d/N)
    (np : 0 < N) (gp : 0 < γ) (large : Scale N d γ η a)
    (weight : WeightTest U w A.freeCount d) :
    ∃ B, Balanced H U L A F w d γ η a B := by
  obtain ⟨B,good,spread⟩ :=
    regional H U L A F w out large.pos half inside host sep sides near np gp large.room weight
  have enough : (d:ℝ)/2 ≤ r := by
    have le : (d:ℝ) ≤ 2*r := by exact_mod_cast half
    linarith only [le]
  refine ⟨B,B.miss_total_eq A,count_total B A,spread,good,at_most B,parity A B,?_,?_,?_,?_⟩
  · intro S hs R eq D opp dis m cap total
    exact grouped_pair A B F good S R D hs eq opp dis m cap
      (large.grouped.trans_le enough) total
  · intro S R hr D opp dis outer β offset i
    exact ordinary B S R D opp dis outer large.pos offset i
      (spread.size i R (watch_side H U L hr))
  · intro S hs β load
    exact within_average A B F good S hs load
  · intro S hs R eq cap
    exact balanced_score A B F good S R hs eq cap (large.ungrouped.trans_le enough)

end
end MultiTotal.GroupBalance
