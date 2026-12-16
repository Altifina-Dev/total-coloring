import MultiOdd.Criterion
import MultiOdd.Shape
import MultiTotal.AllDegrees

/-! Sufficient conditions for Lemma 11.1 on an assembled graph.
The tests involve vertex degrees, local replacement data, and
the surviving reserve outside the replacement groups. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

variable {I : Type} [Fintype V] (S : I → Finset V)

structure Conditions (θ : ℝ) : Prop where
  positive : 1 ≤ p
  small : θ ≤ 1/200
  scale : 4 ≤ θ*p
  degree : ∀ x, G.deg x + 1 ≤ p
  thin : Thin G (untouched S)
  apart : Pairwise fun i j => Disjoint (S i) (S j)
  reserve : ∃ R d₀ loss β, Outside G p (untouched S) R d₀ loss β
  groups : ∀ i, Shape G p θ (S i)
  room : ∀ i, (p:ℝ)/50 ≤ (G.boundary (S i)).card →
    ∀ x ∈ untouched S, free G p θ (S i) x

variable {G p S} {θ : ℝ}

theorem Conditions.estimate (h : Conditions G p S θ) : Estimate G p S θ :=
  ⟨h.degree,h.thin,h.small,h.apart,h.reserve,
    fun i _ met => (h.groups i).visit (by linarith only [h.small]) h.scale met,h.room⟩

theorem Conditions.index (h : Conditions G p S θ) : G.index ≤ p :=
  theorem_2_2 G p (h.estimate.delta h.positive) h.estimate.sparse

theorem Conditions.edges (h : Conditions G p S θ) : G.Edges p :=
  G.edges_index.mono h.index

theorem Conditions.color (h : Conditions G p S θ) :
    ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star univ x) := by
  obtain ⟨c,ok,below⟩ := h.edges
  refine ⟨fun e => ⟨c e,below e⟩,fun x e he f hf eq => ?_⟩
  exact ok x he hf (congrArg Fin.val eq)

end
end MultiTotal.Odd
