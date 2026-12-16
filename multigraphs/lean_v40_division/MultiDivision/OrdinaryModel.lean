import MultiDivision.OrdinaryShape
import MultiDivision.Expand

/-! On an ordinary part no name of the original late graph is internal.
The boundary of its assembled block carries the same names, with the
same colors. Thus the parity bound applies to the expanded painting. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {B T : I → Type} [∀ j, Fintype (B j)] [∀ j, Fintype (T j)]
    {loc : V → Option (Σ i, B i)} {sep : Separate G loc} {K : ∀ i, Graph (B i) (T i)}
    {p : ℕ} (A : (assemble G loc sep K).Painting (Fin p))

theorem expand_boundary (i : I) (c : Fin p) :
    ((G.boundary (part loc i)).filter fun f => (expand A).color f = c).card =
      (((assemble G loc sep K).boundary (block V B i)).filter fun f => A.color f = c).card := by
  have cut (f : E) : f ∈ G.boundary (part loc i) ↔
      Sum.inl f ∈ (assemble G loc sep K).boundary (block V B i) := by
    simp only [Graph.boundary,part,mem_filter,mem_univ,true_and]
    rfl
  apply card_bij (fun f _ => Sum.inl f)
  · intro f hf
    obtain ⟨hit,eq⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(cut f).mp hit,eq⟩
  · exact fun _ _ _ _ eq => Sum.inl.inj eq
  · rintro (f | t) ht
    · obtain ⟨hit,eq⟩ := mem_filter.mp ht
      exact ⟨f,mem_filter.mpr ⟨(cut f).mpr hit,eq⟩,rfl⟩
    · have cross : t ∈ (blocks V K).boundary (block V B i) := by
        have old := (mem_filter.mp ht).1
        simp only [Graph.boundary,mem_filter,mem_univ,true_and] at old ⊢
        exact old
      rw [blocks_boundary] at cross
      exact (notMem_empty t cross).elim

variable {C : Type} [Fintype C] {i : I} {θ : ℝ} {S : Finset V}

/-- Apply to the location, models and arbitrary final coloring supplied
by a single witness of Bits.Divided. -/
theorem ordinary_columns (early : C → ℕ) (eq : part loc i = S)
    (model : Model (K i) p (G.boundary S).card (load G loc i) θ)
    (empty : G.inside S = ∅)
    (enough : Fintype.card (C ⊕ Fin p) - 2*S.card ≤ (G.boundary S).card)
    (quota : ((Fintype.card (C ⊕ Fin p) - 2*S.card : ℕ) : ℝ) ≤ θ*p/2) :
    let T := Ordinary.columns S.card (Sum.elim early ((expand A).coverage S))
    T.card ≤ 2*S.card ∧ ((p:ℝ)/50 ≤ (G.boundary S).card → θ*p/2 ≤ (T.card:ℝ)) := by
  subst S
  have installed := shape G loc sep K i model
  have cut := boundary G loc sep K i
  rw [← cut] at enough ⊢
  refine installed.ordinary_columns A _ _ Function.Embedding.inr ?_ ?_ enough quota
  · intro j
    change (expand A).coverage (part loc i) j = _
    rw [(expand A).coverage_boundary,empty,filter_empty,card_empty,mul_zero,add_zero]
    exact expand_boundary A i j
  · intro j
    exact card_filter_le (part loc i) ((expand A).hit j)

end
end MultiTotal.Attach
