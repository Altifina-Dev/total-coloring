import MultiRounding.Sample
import MultiDistribution.Law
import Mathlib.Data.Fintype.Sigma

/-! The original edge names are shared. Auxiliary edges are private
to their factors, including parallel copies on the same pair. -/

namespace MultiTotal.Rounding

open Finset Distribution
open scoped Classical
noncomputable section

private theorem mem_bundle {V E : Type} [Fintype E] (G : Graph V E) (x y : V) (e : E) :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  simp only [Graph.bundle,mem_filter,mem_univ,true_and]

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)

abbrev Pooled := E ⊕ Σ c, AugEdge (q c).a

def pool : Graph V (Pooled G P q) where
  a := Sum.elim G.a (fun r => r.2.val.1)
  b := Sum.elim G.b (fun r => r.2.val.2)
  ne := by
    rintro (e | r)
    · exact G.ne e
    · exact r.2.property.1

def addFactor (c : C) : E ⊕ AugEdge (q c).a ↪ Pooled G P q where
  toFun := Sum.elim Sum.inl (fun r => Sum.inr ⟨c,r⟩)
  inj' := by
    rintro (e | r) (f | s) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)

theorem addFactor_inc (c : C) (x : V) (e : E ⊕ AugEdge (q c).a) :
    (pool G P q).Inc x (addFactor G P q c e) ↔ (aug G (q c).a).Inc x e := by
  cases e <;> rfl

theorem pool_auxiliary (c : C) (r : AugEdge (q c).a) :
    ∃ i, r.val.1 ∈ (P c).B i ∧ r.val.2 ∈ (P c).B i ∧
      (((P c).R i).Nonempty →
        (r.val.1 ∈ (P c).L i ∧ r.val.2 ∈ (P c).R i) ∨
        (r.val.1 ∈ (P c).R i ∧ r.val.2 ∈ (P c).L i)) :=
  (q c).pairs _ _ r.property.2

variable [Fintype (Pooled G P q)]

def available (c : C) : Finset (Pooled G P q) :=
  univ.filter fun e => Sum.elim (fun a => a ∈ (P c).F) (fun r => r.1 = c) e

@[simp] theorem available_inl (c : C) (e : E) :
    Sum.inl e ∈ available G P q c ↔ e ∈ (P c).F := by
  simp [available]

@[simp] theorem available_inr (c : C) (r : Σ j, AugEdge (q j).a) :
    Sum.inr r ∈ available G P q c ↔ r.1 = c := by
  simp [available]

theorem available_disjoint (dis : Pairwise fun c j => Disjoint (P c).F (P j).F) :
    Pairwise fun c j => Disjoint (available G P q c) (available G P q j) := by
  intro c j ne
  refine disjoint_left.mpr ?_
  rintro (e | r) a b
  · exact disjoint_left.mp (dis ne) ((available_inl G P q c e).mp a)
      ((available_inl G P q j e).mp b)
  · exact ne (((available_inr G P q c r).mp a).symm.trans ((available_inr G P q j r).mp b))

theorem pool_bundle (base : ∀ c, (P c).Base) {x y : V} (reg : ∀ c, x ∈ (P c).M) :
    (pool G P q).bundle x y = (G.bundle x y).map Function.Embedding.inl := by
  ext e
  cases e with
  | inl e =>
    simp [mem_bundle,Graph.Inc,pool]
  | inr r =>
    obtain ⟨c,a⟩ := r
    obtain ⟨i,l,r,_⟩ := pool_auxiliary G P q c a
    have away := ((base c).groups.regular x).mp (reg c) i
    have no : ¬ (pool G P q).Inc x (.inr ⟨c,a⟩) := by
      change ¬ (a.val.1 = x ∨ a.val.2 = x)
      exact fun h => away (h.elim (fun e => e ▸ l) (fun e => e ▸ r))
    simp [Graph.bundle,no]

theorem pool_mult (base : ∀ c, (P c).Base) {X : Finset V} (reg : ∀ c, X ⊆ (P c).M)
    {μ : ℕ} (bound : ∀ x ∈ X, ∀ y ∈ X, (G.bundle x y).card ≤ μ) :
    ∀ x ∈ X, ∀ y ∈ X, ((pool G P q).bundle x y).card ≤ μ := by
  intro x hx y hy
  rw [pool_bundle G P q base (fun c => reg c hx), card_map]
  exact bound x hx y hy

end
end MultiTotal.Rounding
