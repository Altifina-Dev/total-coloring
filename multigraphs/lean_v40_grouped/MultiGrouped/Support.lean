import MultiGrouped.Place
import MultiGrouped.Map

/-! Each original edge keeps its name, including parallel copies.
At a grouped or exterior vertex the original names exhaust the active
star by equality of the cardinalities. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

structure Support (C : Grouping P J) (G : Graph V E) (H : Graph (V ⊕ U) F)
    (A : Finset F) (d : ℕ) where
  name : ↥(G.keptEdges P) ↪ ↥A
  left : ∀ e, H.a (name e).val = .inl (G.a e.val)
  right : ∀ e, H.b (name e).val = .inl (G.b e.val)
  degree : ∀ x, ¬ C.inside x → (H.star A x).card = d
  load : ∀ j, ∀ x ∈ C.body j, (H.star A (.inl x)).card = (G.star (G.keptEdges P) x).card

namespace Support

variable (S : Support C G H A d) (B : Packing C G μ d θ)

theorem exhaust {x : V} (card : (H.star A (.inl x)).card = (G.star (G.keptEdges P) x).card)
    (e : ↥A) (inc : H.Inc (.inl x) e.val) : ∃ f, S.name f = e := by
  let T := G.spanning (G.keptEdges P)
  let W := H.spanning A
  have sub : (T.star univ x).map S.name ⊆ W.star univ (.inl x) := by
    intro q hq
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hq
    refine W.mem_star.mpr ⟨mem_univ _,?_⟩
    have := (T.mem_star.mp hf).2
    simpa only [W,Inc,spanning,S.left,S.right,Sum.inl.injEq] using
      (show G.a f.val = x ∨ G.b f.val = x from this)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_map]
    change (H.spanning A).deg _ ≤ (G.spanning (G.keptEdges P)).deg _
    rw [H.spanning_deg,G.spanning_deg,card])
  have hit : e ∈ W.star univ (.inl x) := W.mem_star.mpr ⟨mem_univ _,inc⟩
  rw [← eq] at hit
  obtain ⟨f,_,ef⟩ := mem_map.mp hit
  exact ⟨f,ef⟩

include S in
theorem no_loop : ∀ e ∈ A, B.project (H.a e) ≠ B.project (H.b e) := by
  intro e he eq
  by_cases h : C.inside (H.a e)
  · obtain ⟨j,x,hx,a⟩ := h
    obtain ⟨f,ef⟩ := S.exhaust (S.load j x hx) ⟨e,he⟩ (Or.inl a)
    have h' : B.project (H.a (S.name f).val) = B.project (H.b (S.name f).val) := by
      rw [ef]
      exact eq
    rw [S.left,S.right] at h'
    exact B.distinct f.property h'
  · exact H.ne e (B.isolated h _ eq.symm).symm

def graph : Graph (B.Point U) ↥A := H.push A B.project (S.no_loop B)

@[simp] theorem name_a (e : G.keptEdges P) :
    (S.graph B).a (S.name e) = B.project (.inl (G.a e.val)) :=
  congrArg B.project (S.left e)

@[simp] theorem name_b (e : G.keptEdges P) :
    (S.graph B).b (S.name e) = B.project (.inl (G.b e.val)) :=
  congrArg B.project (S.right e)

theorem regular (x : {x : V ⊕ U // ¬ C.inside x}) : (S.graph B).deg (.inl x) = d := by
  rw [← B.outside x.property]
  exact (H.push_deg_at A _ (S.no_loop B) (B.isolated x.property)).trans (S.degree x x.property)

theorem mult [Fintype V] [Fintype U] [Fintype F] (hm : H.mu ≤ μ)
    (x y : {x : V ⊕ U // ¬ C.inside x}) : ((S.graph B).bundle (.inl x) (.inl y)).card ≤ μ := by
  rw [← B.outside x.property,← B.outside y.property]
  exact (H.push_bundle_le A _ (S.no_loop B) (B.isolated x.property)
    (B.isolated y.property)).trans hm

end Support
end
end MultiTotal.Graph
