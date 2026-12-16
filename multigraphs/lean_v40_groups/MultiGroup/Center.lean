import MultiTotalNext.PadUnion

/-!
Insert the center as a new vertex. An old edge keeps its name in the
left summand. In the right summand an edge is named by its representative
and the index of its copy at that representative.
-/

namespace MultiTotal.Group

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} (H : Graph V E) (arc : V → ℕ)

private theorem bundle_iff [Fintype E] {v w : V} {e : E} :
    e ∈ H.bundle v w ↔ v ≠ w ∧ H.Inc v e ∧ H.Inc w e := by
  rw [bundle,mem_filter,and_iff_right (mem_univ _)]

private def liftOld : Graph (Option V) E :=
  ⟨fun e => some (H.a e),fun e => some (H.b e),fun e h => H.ne e (Option.some.inj h)⟩

private def spokes : Graph (Option V) (Σ x, Fin (arc x)) :=
  ⟨fun _ => none,fun e => some e.1,fun _ => by simp⟩

def center : Graph (Option V) (E ⊕ Σ x, Fin (arc x)) :=
  (liftOld H).overlay (spokes arc)

theorem center_old (e : E) :
    (center H arc).a (.inl e) = some (H.a e) ∧ (center H arc).b (.inl e) = some (H.b e) :=
  ⟨rfl,rfl⟩

theorem center_new (x : V) (i : Fin (arc x)) :
    (center H arc).a (.inr ⟨x,i⟩) = none ∧ (center H arc).b (.inr ⟨x,i⟩) = some x :=
  ⟨rfl,rfl⟩

variable [Fintype V] [Fintype E]

private theorem at_spoke (x : V) :
    (univ.filter fun e : Σ v, Fin (arc v) => e.1 = x).card = arc x := by
  rw [card_filter,Fintype.sum_sigma,sum_eq_single_of_mem x (mem_univ _)]
  · simp
  · intro y _ ne
    simp [ne]

theorem center_degree : (center H arc).deg none = ∑ x, arc x := by
  have empty : (liftOld H).star univ none = ∅ := by
    ext e
    simp [Inc,liftOld]
  have all : (spokes arc).star univ none = univ := by
    ext e
    simp [Inc,spokes]
  rw [center,overlay_deg,deg,deg,empty,all,card_empty,zero_add,card_univ,
    Fintype.card_sigma]
  simp

theorem center_degree_some (x : V) :
    (center H arc).deg (some x) = H.deg x + arc x := by
  have retained : (liftOld H).star univ (some x) = H.star univ x := by
    ext e
    simp [Inc,liftOld]
  have add : (spokes arc).star univ (some x) =
      univ.filter (fun e : Σ v, Fin (arc v) => e.1 = x) := by
    ext e
    rw [Graph.mem_star,mem_filter]
    simp [Inc,spokes]
  rw [center,overlay_deg,deg,deg,retained,add,at_spoke]
  rfl

theorem center_bundle (x y : V) :
    ((center H arc).bundle (some x) (some y)).card = (H.bundle x y).card := by
  have retained : (liftOld H).bundle (some x) (some y) = H.bundle x y := by
    ext e
    rw [bundle_iff,bundle_iff]
    simp [Inc,liftOld]
  have no : (spokes arc).bundle (some x) (some y) = ∅ := by
    ext e
    rw [bundle_iff]
    simp only [Inc,spokes]
    grind
  rw [center,overlay_bundle,retained,no,card_empty,add_zero]

theorem center_arcs (x : V) : ((center H arc).bundle none (some x)).card = arc x := by
  have no : (liftOld H).bundle none (some x) = ∅ := by
    ext e
    rw [bundle_iff]
    simp [Inc,liftOld]
  have add : (spokes arc).bundle none (some x) =
      univ.filter (fun e : Σ v, Fin (arc v) => e.1 = x) := by
    ext e
    rw [bundle_iff,mem_filter]
    simp [Inc,spokes]
  rw [center,overlay_bundle,no,card_empty,zero_add,add,at_spoke]

theorem center_arcs_rev (x : V) : ((center H arc).bundle (some x) none).card = arc x := by
  have swap : (center H arc).bundle (some x) none = (center H arc).bundle none (some x) := by
    ext e
    rw [bundle_iff,bundle_iff]
    grind
  rw [swap,center_arcs]

end
end MultiTotal.Group
