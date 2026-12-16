import MultiTotal.ContractVertices
import MultiTotal.Density

/-!
# Edges and colors under contraction

Only the interior edges disappear. In particular two edges that become
parallel under contraction keep their original, distinct names.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (S : Finset V)

abbrev CEdge := {e // e ∈ G.outside S}

def contract : Graph (CVertex S) (G.CEdge S) where
  a e := collapse S (G.a e.val)
  b e := collapse S (G.b e.val)
  ne e := by
    intro eq
    by_cases ha : G.a e.val ∈ S
    · have hb := (collapse_none S).mp (eq.symm.trans ((collapse_none S).mpr ha))
      exact (mem_sdiff.mp e.property).2 (mem_filter.mpr ⟨mem_univ _, ha, hb⟩)
    · let v : {v // v ∉ S} := ⟨G.a e.val, ha⟩
      have hv : collapse S (G.a e.val) = some v := (collapse_some S).mpr rfl
      exact G.ne _ ((collapse_some S).mp (eq.symm.trans hv)).symm

theorem contract_inc (e : G.CEdge S) {v : V} (h : G.Inc v e.val) :
    (G.contract S).Inc (collapse S v) e := by
  rcases h with h | h
  · exact Or.inl (congrArg (collapse S) h)
  · exact Or.inr (congrArg (collapse S) h)

theorem contract_some (e : G.CEdge S) (v : {v // v ∉ S}) :
    (G.contract S).Inc (some v) e ↔ G.Inc v.val e.val := by
  change collapse S (G.a e.val) = some v ∨ collapse S (G.b e.val) = some v ↔ _
  rw [collapse_some, collapse_some]
  rfl

theorem contract_none (e : G.CEdge S) :
    (G.contract S).Inc none e ↔ e.val ∈ G.boundary S := by
  change collapse S (G.a e.val) = none ∨ collapse S (G.b e.val) = none ↔ _
  rw [collapse_none, collapse_none]
  simp only [boundary, mem_filter, mem_univ, true_and]
  constructor
  · intro hn he
    apply (mem_sdiff.mp e.property).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact hn.elim (fun h => ⟨h, he.mp h⟩) (fun h => ⟨he.mpr h, h⟩)
  · intro hn
    by_cases ha : G.a e.val ∈ S
    · exact Or.inl ha
    · exact Or.inr (Classical.byContradiction fun hb =>
        hn ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩)

theorem contract_degree [Fintype V] {d : ℕ} (hd : G.delta ≤ d)
    (hb : (G.boundary S).card ≤ d) : (G.contract S).delta ≤ d := by
  apply Finset.sup_le
  intro v _
  cases v with
  | none =>
    apply le_trans _ hb
    apply card_le_card_of_injOn Subtype.val
    · exact fun e he => (G.contract_none S e).mp (((G.contract S).mem_star.mp he).2)
    · exact fun _ _ _ _ h => Subtype.ext h
  | some v =>
    apply le_trans _ ((G.deg_le v.val).trans hd)
    apply card_le_card_of_injOn Subtype.val
    · intro e he
      exact G.mem_star.mpr ⟨mem_univ _,
        (G.contract_some S e v).mp (((G.contract S).mem_star.mp he).2)⟩
    · exact fun _ _ _ _ h => Subtype.ext h

/-- Pull a total coloring of the quotient back to the exterior. -/
theorem contract_exterior {k : ℕ} (h : (G.contract S).Total k) :
    ∃ z u c, G.Exterior S k z u c := by
  obtain ⟨u, c, hu, hc, he⟩ := h
  let w : V → ℕ := fun v => u (collapse S v)
  let t : E → ℕ := fun e => if h : e ∈ G.outside S then c ⟨e, h⟩ else 0
  have col (e : E) (he : e ∈ G.outside S) : t e = c ⟨e, he⟩ := by
    simp [t, he]
  have at_vertex (v : CVertex S) {e a : E} (h₁ : e ∈ G.outside S)
      (h₂ : a ∈ G.outside S) (i₁ : (G.contract S).Inc v ⟨e, h₁⟩)
      (i₂ : (G.contract S).Inc v ⟨a, h₂⟩) (eq : t e = t a) : e = a := by
    rw [col e h₁, col a h₂] at eq
    exact congrArg Subtype.val (hc v
      ((G.contract S).mem_star.mpr ⟨mem_univ _, i₁⟩)
      ((G.contract S).mem_star.mpr ⟨mem_univ _, i₂⟩) eq)
  have out {e : E} (h : e ∈ G.boundary S) : e ∈ G.outside S := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hi
    obtain ⟨_, ha, hb⟩ := mem_filter.mp hi
    exact (mem_filter.mp h).2 ⟨fun _ => hb, fun _ => ha⟩
  refine ⟨u none, w, t, hu.1 none, fun v => hu.1 _, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact congrArg u ((collapse_none S).mpr hv)
  · intro e h
    exact hu.2 ⟨e, h⟩
  · intro v e h₁ a h₂ eq
    obtain ⟨h₁, i₁⟩ := G.mem_star.mp h₁
    obtain ⟨h₂, i₂⟩ := G.mem_star.mp h₂
    exact at_vertex (collapse S v) h₁ h₂ (G.contract_inc S _ i₁) (G.contract_inc S _ i₂) eq
  · intro e h
    rw [col e h]
    exact ⟨(he ⟨e, h⟩).1, fun v hi => (he ⟨e, h⟩).2 _ (G.contract_inc S _ hi)⟩
  · intro e h₁ a h₂ eq
    exact at_vertex none (out h₁) (out h₂)
      ((G.contract_none S _).mpr h₁) ((G.contract_none S _).mpr h₂) eq

end
end MultiTotal.Graph
