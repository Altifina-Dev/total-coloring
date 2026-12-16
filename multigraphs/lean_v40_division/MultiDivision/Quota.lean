import MultiDivision.Combine
import MultiDivision.OrdinaryModel
import MultiDivision.Labels
import MultiSurvive.Family

/-! The parity test refers to the numbers of vertices covered
by the actual edge colors on the original boundary graph. -/

namespace MultiTotal.Bits

open Finset Graph Attach TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J C : Type} [Fintype V] [Fintype J] [Fintype C]
    {B T : J → Type} [∀ j, Fintype (B j)] [∀ j, Fintype (T j)]
    {G : Graph V E} {D R : Finset E} {loc : V → Option (Σ i, B i)}
    {sep : Separate (G.spanning D) loc} {K : ∀ i, Graph (B i) (T i)}
    {p d : ℕ} {θ : ℝ} {S : Finset V} {l : J}
    {M : (assemble (G.spanning D) loc sep K).Painting (Fin p)}
    {A : (G.spanning R).Painting (C ⊕ Fin p)}

structure Quota (G : Graph V E) (D : Finset E) (S : Finset V) (q p : ℕ) (u : ℝ) : Prop where
  empty : (G.spanning D).inside S = ∅
  enough : q - 2*S.card ≤ ((G.spanning D).boundary S).card
  upper : ((q - 2*S.card : ℕ) : ℝ) ≤ u*p/2

theorem quota_bound (fresh : ∀ x c, A.hit (.inr c) x ↔ (expand M).hit c x)
    (eq : part loc l = S)
    (model : Model (K l) p ((G.spanning D).boundary S).card (load (G.spanning D) loc l) θ)
    (quota : Quota G D S (Fintype.card C+p) p θ) :
    let U := Ordinary.columns S.card (A.coverage S)
    U.card ≤ 2*S.card ∧ ((p:ℝ)/50 ≤ ((G.spanning D).boundary S).card → θ*p/2 ≤ (U.card:ℝ)) := by
  let early (c : C) := A.coverage S (.inl c)
  have same : A.coverage S = Sum.elim early ((expand M).coverage S) := by
    funext c
    cases c with
    | inl c => rfl
    | inr c => exact (expand M).coverage_of_hit A Function.Embedding.inr fresh S c
  rw [same]
  apply ordinary_columns M early eq model quota.empty
  · rw [Fintype.card_sum,Fintype.card_fin]
    exact quota.enough
  · rw [Fintype.card_sum,Fintype.card_fin]
    exact quota.upper

end
end MultiTotal.Bits
