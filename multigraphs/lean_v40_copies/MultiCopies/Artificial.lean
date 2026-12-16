import MultiFactors.Ground

/-!
Each regular vertex has an index for artificial edges. At padding
vertices this index differs from the one for virtual edges, since
only the latter has positive initial load. Testing the old classes
on singletons lets us extend both identities to arbitrary subsets.
-/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical

variable {V E C J : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p} {A B : Finset E}

private theorem extend_class [DecidableEq E] (P : Plan G J p) (x : V) (i : Fin p)
    (q : E → Prop) [DecidablePred q]
    (old : ∀ D ⊆ A, P.cl D x i = ((G.star D x).filter q).card)
    (added : ∀ e ∈ B, G.Inc x e → (P.lab x e i = true ↔ q e))
    (D : Finset E) (sub : D ⊆ A ∪ B) :
    P.cl D x i = ((G.star D x).filter q).card := by
  apply congrArg Finset.card
  refine filter_congr fun e he => ?_
  obtain ⟨hd,inc⟩ := G.mem_star.mp he
  rcases mem_union.mp (sub hd) with ha | hb
  · have one := old {e} (singleton_subset_iff.mpr ha)
    by_cases h : P.lab x e i = true <;> by_cases eq : q e <;>
      simp [Plan.cl, Graph.star, filter_singleton, inc, h, eq] at one ⊢
  · exact added e hb inc

variable [Fintype E] [DecidableEq V] [DecidableEq E] (T : Frame P C)

theorem artificial_index (h : T.Legal A) :
    ∃ idx : V → Option (Fin p), ∀ x, x ∈ P.X ∨ x ∈ P.W →
      ∃ i, idx x = some i ∧ P.cl T.A x i = 0 ∧
        ∀ D ⊆ A, P.cl D x i = (G.star (D \ D.filter P.realEdge) x).card := by
  let idx (x : V) := if hx : x ∈ P.X ∨ x ∈ P.W then some (h.art x hx).choose else none
  refine ⟨idx, ?_⟩
  intro x hx
  exact ⟨(h.art x hx).choose, dite_eq_left hx, (h.art x hx).choose_spec⟩

theorem legal_add (h : T.Legal A)
    (hn : ∀ x ∈ T.pad, 0 < (G.star (T.A ∩ T.virtual) x).card)
    (extra : ∀ e ∈ B, ¬ P.realEdge e ∧ e ∉ T.virtual ∧ T.tag (G.a e) ≠ T.tag (G.b e))
    (hm : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y ∩ (A ∪ B)).card ≤ T.μ)
    (hp : T.pad ⊆ P.X) (idx : V → Option (Fin p))
    (art : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∃ i, idx x = some i ∧ P.cl T.A x i = 0 ∧
      ∀ D ⊆ A, P.cl D x i = (G.star (D \ D.filter P.realEdge) x).card)
    (label : ∀ e ∈ B, ∀ x, G.Inc x e → ∀ i, P.lab x e i = true ↔ idx x = some i) :
    T.Legal (A ∪ B) := by
  refine ⟨?_, hm, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with ha | hb
    · exact h.tags e ha
    · exact iff_of_false (extra e hb).1 (extra e hb).2.2
  · intro x hx
    obtain ⟨i,hi,old⟩ := h.virt x hx
    obtain ⟨j,hj,hz,_⟩ := art x (Or.inl (hp hx))
    have off : idx x ≠ some i := by
      intro eq
      have same : j = i := Option.some.inj (hj.symm.trans eq)
      have pos := hn x hx
      rw [← hi, ← same, hz] at pos
      exact (lt_irrefl _ pos)
    have fv (D : Finset E) :
        G.star (D ∩ T.virtual) x = (G.star D x).filter (fun e => e ∈ T.virtual) := by
      ext e
      simp only [Graph.mem_star, mem_inter, mem_filter]
      tauto
    refine ⟨i,hi,?_⟩
    simp_rw [fv] at old ⊢
    apply extend_class P x i _ old
    intro e he inc
    rw [label e he x inc i]
    exact iff_of_false off (extra e he).2.1
  · intro x hx
    obtain ⟨i,hi,hz,old⟩ := art x hx
    have fa (D : Finset E) :
        G.star (D \ D.filter P.realEdge) x = (G.star D x).filter (fun e => ¬ P.realEdge e) := by
      ext e
      simp only [Graph.mem_star, mem_sdiff, mem_filter]
      tauto
    refine ⟨i,hz,?_⟩
    simp_rw [fa] at old ⊢
    apply extend_class P x i _ old
    intro e he inc
    rw [label e he x inc i]
    exact iff_of_true hi (extra e he).1

end MultiTotal.Layers
