import MultiMain.Helpers
import MultiMain.Candidates
import MultiMain.Imbalance

/-! Pair the regular deficits on opposite sides of each paired pad.
The forbidden graph contains every issued name, including any that
no longer belongs to the available set. -/

namespace MultiTotal.Switch

open Finset Graph Stage
open scoped Classical

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]

theorem exchange (G : Graph V E) (C T issued : Finset E) (Q : V → Finset E)
    (L Z : I → Finset V) {d N : ℕ} {γ : ℝ}
    (sub : T ⊆ C) (covered : C ⊆ issued)
    (cap : ∀ x, (G.star C x).card ≤ d) (low : ∀ x, (G.star issued x).card ≤ 2*d)
    (dp : 0 < d) (gp : 0 < γ) (area : 8 ≤ (N:ℝ)*γ)
    (size : ∀ i, 900*N*d ≤ (Z i).card)
    (near : ∀ i, ∀ z ∈ Z i, γ*d/3 ≤ (G.star T z).card)
    (cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star T z, G.other z e ∈ L i)
    (simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star T z))
    (sl : ∀ i, deficits G Q (L i) ≤ d) (sz : ∀ i, deficits G Q (Z i) ≤ d)
    (sepL : Pairwise fun i j => Disjoint (L i) (L j))
    (sepZ : Pairwise fun i j => Disjoint (Z i) (Z j))
    (sep : ∀ i j, Disjoint (L i) (Z j)) :
    ∃ (A : Finset E) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (r : V → ℕ),
      A ⊆ T ∧ Exchange G C Q A (simpleNames H) r ∧
      (∀ a b, H.Adj a b → ¬ (G.view issued).Adj a b ∧
        ∃ i, (a ∈ L i ∧ b ∈ Z i) ∨ (b ∈ L i ∧ a ∈ Z i)) ∧
      (∀ z, r z ≤ (incoming G Q z \ Q z).card) ∧
      ∀ i, (∑ z ∈ L i, r z) = deficits G Q (L i) - deficits G Q (Z i) ∧
        (∑ z ∈ Z i, r z) = deficits G Q (Z i) - deficits G Q (L i) := by
  let q (x : V) := (incoming G Q x \ Q x).card
  have good := stage_candidates G T L Z q sub cap dp gp area size near cross simple sl sz
  exact switch_names G C T Q (G.view issued) L Z q (candidate_edges G T L Z)
    sub (G.view_mono covered) (fun _ => rfl) sepL sepZ sep (fun i => (good i).1)
    (fun i => (good i).2.1) (fun i => (good i).2.2.1)
    (fun z => (Factor.view_degree G issued z).trans (low z)) (fun i => (good i).2.2.2)

end MultiTotal.Switch
