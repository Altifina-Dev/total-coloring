import MultiCopies.Artificial

/-! Extend legality to real virtual names on padding vertices.
The singleton test in MultiCopies.Artificial also applies here.
A positive initial virtual degree separates the virtual index from
the initially empty index for artificial names. -/

namespace MultiTotal.Switch

open Finset Division
open scoped Classical

/- Adapted from the singleton argument of Layers.extend_class in MultiCopies.Artificial. -/
private theorem extend_label {V E J : Type} [DecidableEq E] {G : Graph V E}
    {p : ℕ} {A B : Finset E} (P : Plan G J p) (x : V) (i : Fin p)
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
      simp [Plan.cl,Graph.star,filter_singleton,inc,h,eq] at one ⊢
  · exact added e hb inc

variable {V E C J : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p} {A B : Finset E}
    [Fintype E] [DecidableEq V] [DecidableEq E] (T : Frame P C)

theorem virtual_index (h : T.Legal A) :
    ∃ idx : V → Option (Fin p), ∀ x ∈ T.pad, ∃ i, idx x = some i ∧
      P.cl T.A x i = (G.star (T.A ∩ T.virtual) x).card ∧
      ∀ D ⊆ A, P.cl D x i = (G.star (D ∩ T.virtual) x).card := by
  let idx (x : V) := if hx : x ∈ T.pad then some (h.virt x hx).choose else none
  refine ⟨idx,?_⟩
  intro x hx
  exact ⟨(h.virt x hx).choose,dite_eq_left hx,(h.virt x hx).choose_spec⟩

theorem virtual_add (h : T.Legal A)
    (hn : ∀ x ∈ T.pad, 0 < (G.star (T.A ∩ T.virtual) x).card)
    (extra : ∀ e ∈ B, P.realEdge e ∧ e ∈ T.virtual ∧ T.tag (G.a e) = T.tag (G.b e) ∧
      G.a e ∈ T.pad ∧ G.b e ∈ T.pad)
    (hm : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y ∩ (A ∪ B)).card ≤ T.μ)
    (_hp : T.pad ⊆ P.X) (idx : V → Option (Fin p))
    (virt : ∀ x ∈ T.pad, ∃ i, idx x = some i ∧
      P.cl T.A x i = (G.star (T.A ∩ T.virtual) x).card ∧
      ∀ D ⊆ A, P.cl D x i = (G.star (D ∩ T.virtual) x).card)
    (label : ∀ e ∈ B, ∀ x, G.Inc x e → ∀ i, P.lab x e i = true ↔ idx x = some i) :
    T.Legal (A ∪ B) := by
  refine ⟨?_,hm,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with ha | hb
    · exact h.tags e ha
    · exact iff_of_true (extra e hb).1 (extra e hb).2.2.1
  · intro x hx
    obtain ⟨i,hi,start,old⟩ := virt x hx
    have fv (D : Finset E) :
        G.star (D ∩ T.virtual) x = (G.star D x).filter (fun e => e ∈ T.virtual) := by
      ext e
      simp only [Graph.mem_star,mem_inter,mem_filter]
      tauto
    refine ⟨i,start,?_⟩
    simp_rw [fv] at old ⊢
    apply extend_label P x i _ old
    intro e he inc
    rw [label e he x inc i]
    exact iff_of_true hi (extra e he).2.1
  · intro x hx
    obtain ⟨i,zero,old⟩ := h.art x hx
    have fa (D : Finset E) :
        G.star (D \ D.filter P.realEdge) x = (G.star D x).filter (fun e => ¬ P.realEdge e) := by
      ext e
      simp only [Graph.mem_star,mem_sdiff,mem_filter]
      tauto
    refine ⟨i,zero,?_⟩
    simp_rw [fa] at old ⊢
    apply extend_label P x i _ old
    intro e he inc
    obtain ⟨real,_,_,ha,hb⟩ := extra e he
    have pad : x ∈ T.pad := inc.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    obtain ⟨j,hj,start,_⟩ := virt x pad
    have ne : idx x ≠ some i := by
      intro eq
      have same := Option.some.inj (hj.symm.trans eq)
      have pos := hn x pad
      rw [← start,same,zero] at pos
      exact (lt_irrefl _ pos)
    rw [label e he x inc i]
    exact iff_of_false ne (not_not.mpr real)

end MultiTotal.Switch
