import MultiTotalNext.PadShore
import MultiTotalNext.RoundDouble

/-!
## Eligible targets for pruning after replacements

A working virtual edge at a long vertex reaches a short vertex of the
same block. Distinct such names have distinct targets. Doubling keeps
the copy index in the block label and excludes every artificial edge.
-/

namespace MultiTotal

open Finset TotalColoring.Host Factor
open scoped Classical
noncomputable section

structure PadLayout {V E : Type} (G : Graph V E) (I : Type) where
  block : V → I
  long : Finset V
  short : Finset V
  virtualEdge : E → Prop
  target_of : ∀ x ∈ long, ∀ e, virtualEdge e → G.Inc x e →
    G.other x e ∈ short ∧ block (G.other x e) = block x
  unique : ∀ x ∈ long, ∀ e f, virtualEdge e → virtualEdge f → G.Inc x e → G.Inc x f →
    G.other x e = G.other x f → e = f

namespace PadLayout

variable {V E I : Type} {G : Graph V E} (D : PadLayout G I)
    {H L : Finset V} {Z : Finset E}

theorem target (src : L ⊆ D.long) (away : Disjoint H D.short)
    (virt : ∀ e ∈ Z, D.virtualEdge e) (x) (hx : x ∈ L) (e) (he : e ∈ G.star Z x) :
    G.other x e ∈ D.short ∧ G.other x e ∉ H ∧ D.block (G.other x e) = D.block x := by
  obtain ⟨hz, inc⟩ := G.mem_star.mp he
  obtain ⟨sh, eq⟩ := D.target_of x (src hx) e (virt e hz) inc
  exact ⟨sh, disjoint_right.mp away sh, eq⟩

theorem simple (src : L ⊆ D.long) (virt : ∀ e ∈ Z, D.virtualEdge e)
    (x) (hx : x ∈ L) : Set.InjOn (G.other x) ↑(G.star Z x) := by
  intro e he f hf eq
  obtain ⟨ze, ie⟩ := G.mem_star.mp he
  obtain ⟨zf, jf⟩ := G.mem_star.mp hf
  exact D.unique x (src hx) e f (virt e ze) (virt f zf) ie jf eq

private theorem other_copy (x : V) (b : Bool) (e : E) :
    (doubleHost G).other (x, b) (.inl (e, b)) = (G.other x e, b) := by
  by_cases a : G.a e = x <;> simp [Graph.other, doubleHost, a]

/-- A vertical edge joining the two copies is never eligible. -/
def doubled : PadLayout (doubleHost G) (Bool × I) where
  block x := (x.2, D.block x.1)
  long := D.long ×ˢ univ
  short := D.short ×ˢ univ
  virtualEdge := Sum.elim (fun p => D.virtualEdge p.1) (fun _ => False)
  target_of := by
    rintro ⟨x, b⟩ hx (⟨e, i⟩ | y) he inc
    · obtain ⟨a, rfl⟩ := (inc_layer G x b i e).mp inc
      obtain ⟨sh, eq⟩ := D.target_of x (mem_product.mp hx).1 e he a
      rw [other_copy]
      exact ⟨mem_product.mpr ⟨sh, mem_univ _⟩, Prod.ext rfl eq⟩
    · exact False.elim he
  unique := by
    rintro ⟨x, b⟩ hx (⟨e, i⟩ | y) (⟨f, j⟩ | z) he hf inc jnc eq
    · obtain ⟨a, rfl⟩ := (inc_layer G x b i e).mp inc
      obtain ⟨c, rfl⟩ := (inc_layer G _ _ _ _).mp jnc
      rw [other_copy, other_copy] at eq
      have same := D.unique x (mem_product.mp hx).1 e f he hf a c (congrArg Prod.fst eq)
      rw [same]
    · exact False.elim hf
    · exact False.elim he
    · exact False.elim he

end PadLayout

namespace Graph

variable {V E I : Type} {X Z : I → Type} (G : Graph V E)
    (A : ∀ i, (X i ⊕ Z i) ↪ V) (J : ∀ i, SimpleGraph (X i ⊕ Z i))

def padIndex (v : V) : Option I :=
  if h : ∃ i x, A i x = v then some h.choose else none

theorem padIndex_at (sep : Separate A) (i : I) (x : X i ⊕ Z i) :
    padIndex A (A i x) = some i := by
  have yes : ∃ j y, A j y = A i x := ⟨i, x, rfl⟩
  unfold padIndex
  split
  next h =>
    obtain ⟨y, eq⟩ := h.choose_spec
    exact congrArg some (sep _ _ y x eq)
  next h => exact (h yes).elim

private theorem pair_other (K : SimpleGraph V) (x : V) (e : K.edgeSet)
    (inc : (simpleNames K).Inc x e) :
    s(x, (simpleNames K).other x e) = e.val := by
  rw [← simpleNames_pair K e, Sym2.eq_iff]
  unfold other
  split
  next h => exact Or.inl ⟨h.symm, rfl⟩
  next h => exact Or.inr ⟨(inc.resolve_left h).symm, rfl⟩

private theorem adj_other (K : SimpleGraph V) (x : V) (e : K.edgeSet)
    (inc : (simpleNames K).Inc x e) : K.Adj x ((simpleNames K).other x e) := by
  rw [← K.mem_edgeSet, pair_other K x e inc]
  exact e.property

variable [Fintype V] [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)] {d N : ℕ}

def paddedLayout {h : ∀ i, X i → ℕ} (sep : Separate A) (pads : ∀ i, PadSpec N d (h i) (J i)) :
    PadLayout (G.padded A J) (Option I) where
  block := padIndex A
  long := univ.filter fun v => ∃ i x, A i (.inl x) = v
  short := univ.filter fun v => ∃ i z, A i (.inr z) = v
  virtualEdge := fun e => e.isRight
  target_of := by
    rintro v hv (e | e) he inc
    · cases he
    obtain ⟨_, i, x, rfl⟩ := mem_filter.mp hv
    let K := TotalColoring.Host.join A J
    have adj := adj_other K (A i (.inl x)) e inc
    obtain ⟨y, eq, hy⟩ := (join_at A J sep i (.inl x) _).mp adj
    cases y with
    | inl a =>
      have cross := (pads i).bipartite.mem_of_adj hy
      simp at cross
    | inr z =>
      refine ⟨mem_filter.mpr ⟨mem_univ _, i, z, eq⟩, ?_⟩
      change padIndex A ((simpleNames K).other (A i (.inl x)) e) = _
      rw [← eq, padIndex_at A sep, padIndex_at A sep]
  unique := by
    rintro v _ (e | e) (f | f) he hf a b eq
    · cases he
    · cases he
    · cases hf
    · let K := TotalColoring.Host.join A J
      change (simpleNames K).other v e = (simpleNames K).other v f at eq
      apply congrArg Sum.inr
      apply Subtype.ext
      rw [← pair_other K v e a, ← pair_other K v f b, eq]

theorem padded_long {h : ∀ i, X i → ℕ} (sep : Separate A)
    (pads : ∀ i, PadSpec N d (h i) (J i)) (i : I) (x : X i) :
    A i (.inl x) ∈ (G.paddedLayout A J sep pads).long :=
  mem_filter.mpr ⟨mem_univ _, i, x, rfl⟩

variable [Fintype E] [Fintype I] {P : Parts I V} {B : G.PadGraphs P N d}

abbrev pruneLayout (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i)) :
    PadLayout (G.padHost P B) (Option I) :=
  (G.nonvirtual P N d).paddedLayout (G.padEmbed P N d) B (G.padEmbed_sep P N d) pads

theorem original_long (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i))
    {i : I} {x : V} (hx : x ∈ P.part i) :
    Sum.inl x ∈ (G.pruneLayout pads).long :=
  (G.nonvirtual P N d).padded_long (G.padEmbed P N d) B (G.padEmbed_sep P N d)
    pads i (.inl ⟨x, hx⟩)

theorem original_not_short (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i))
    (x : V) : Sum.inl x ∉ (G.pruneLayout pads).short := by
  intro hx
  obtain ⟨_, i, z, eq⟩ := mem_filter.mp hx
  exact Sum.inr_ne_inl eq

end Graph
end
end MultiTotal
