import MultiFactors.Extract

/-!
For induced tests on regular vertices the pooled graph has no
internal auxiliary pairs. The induced counts therefore pass to
the retained names, even without disjointness of the selections.
-/

namespace MultiTotal.Division

open Finset Distribution Rounding
open scoped Classical

private theorem mem_inside {V E : Type} [Fintype E] (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ G.inside S ↔ G.a e ∈ S ∧ G.b e ∈ S := by
  simp only [Graph.inside,mem_filter,mem_univ,true_and]

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)
  [Fintype (Pooled G P q)]

theorem pool_inside (base : ∀ c, (P c).Base) (S : Finset V) (reg : ∀ c, S ⊆ (P c).M) :
    (pool G P q).inside S = (G.inside S).map Function.Embedding.inl := by
  ext e
  cases e with
  | inl e => simp [mem_inside,pool]
  | inr r =>
    obtain ⟨c,a⟩ := r
    obtain ⟨i,left,_,_⟩ := pool_auxiliary G P q c a
    have out : a.val.1 ∉ S := fun hx =>
      ((base c).groups.regular _).mp (reg c hx) i left
    simp [mem_inside,pool,out]

variable [DecidableEq (Pooled G P q)]

theorem retained_inside [Fintype C] (M : C → Finset (Pooled G P q))
    (base : ∀ c, (P c).Base) (S : Finset V) (reg : ∀ c, S ⊆ (P c).M) :
    ((pool G P q).inside S ∩ univ.biUnion M).card =
      (G.inside S ∩ univ.biUnion (retained G P q M)).card := by
  have eq : (G.inside S).map Function.Embedding.inl ∩ univ.biUnion M =
      (G.inside S ∩ univ.biUnion (retained G P q M)).map Function.Embedding.inl := by
    ext e
    cases e <;> simp
  rw [pool_inside G P q base S reg,eq,card_map]

theorem available_inter (c : C) (R : Finset E) :
    (available G P q c ∩ R.map Function.Embedding.inl).card = ((P c).F ∩ R).card := by
  have eq : available G P q c ∩ R.map Function.Embedding.inl =
      ((P c).F ∩ R).map Function.Embedding.inl := by
    ext e
    cases e <;> simp
  rw [eq,card_map]

end MultiTotal.Division
