import TotalColoring.EdmondsTutteCuts

/-! Lift a perfect matching of the positive support to the original
edge names. The choice is indexed by unordered matching edges, so both
ends use the same name even in the presence of parallel edges. -/

namespace TotalColoring.Edmonds

open Finset SimpleGraph
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] {l r : E → V} {w : E → ℝ}

private theorem hit_singleton {e : E} (ne : l e ≠ r e) (x : V) :
    e ∈ cross l r {x} ↔ x ∈ s(l e, r e) := by
  rw [mem_cross, mem_singleton, mem_singleton, Sym2.mem_iff]
  constructor
  · intro hn
    by_cases h : l e = x
    · exact .inl h.symm
    · exact .inr (by_contra fun k => hn (iff_of_false h (Ne.symm k)))
  · rintro (rfl | rfl) h
    · exact ne (h.mp rfl).symm
    · exact ne (h.mpr rfl)

variable [Fintype V] [DecidableEq E]

theorem Feasible.perfect (h : Feasible l r w) : ∃ M, Perfect l r w M := by
  obtain ⟨M, good⟩ := tutte.mpr h.support_tutte
  have labeled (p : M.edgeSet) : ∃ e, 0 < w e ∧ s(l e, r e) = p.val := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨x, y⟩ := p
    exact (Subgraph.mem_edgeSet.mp hp).adj_sub.2
  let name (p : M.edgeSet) := (labeled p).choose
  have pos (p : M.edgeSet) : 0 < w (name p) := (labeled p).choose_spec.1
  have crosses (p : M.edgeSet) (x : V) : name p ∈ cross l r {x} ↔ x ∈ p.val := by
    have ne : l (name p) ≠ r (name p) := fun eq => (pos p).ne' (h.loop _ eq)
    have ends : s(l (name p), r (name p)) = p.val := (labeled p).choose_spec.2
    rw [hit_singleton ne, ends]
  refine ⟨univ.image name, ?_, ?_⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    exact pos p
  intro x
  let edge := good.1.toEdge ⟨x, good.2 x⟩
  refine card_eq_one.mpr ⟨name edge, ?_⟩
  ext e
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨he, hx⟩
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, eq⟩ := Sym2.mem_iff_exists.mp ((crosses p x).mp hx)
    have step : M.Adj x y := Subgraph.mem_edgeSet.mp (eq ▸ p.property)
    have same : p = edge := (Subtype.ext eq).trans (good.1.toEdge_eq_of_adj step).symm
    exact congrArg name same
  · rintro rfl
    exact ⟨mem_image_of_mem name (mem_univ _),
      (crosses edge x).mpr (good.1.mem_coe_toEdge (good.2 x))⟩

end TotalColoring.Edmonds
