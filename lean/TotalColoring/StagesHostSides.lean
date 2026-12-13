import TotalColoring.StagesSides

/-! A short-side vertex only has neighbors on its own long side.
On the long side all nonvirtual incidences are in the base graph,
including incidences of filler and connector edges. -/

namespace TotalColoring.Host.Parts

open Finset SimpleGraph Restore
open scoped Classical
noncomputable section

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d : ℕ} (R : P.Rows G L d)

theorem virtual_across (i : I) {x y : P.Vertex G L d}
    (hx : x ∈ P.longSet G L d i ∪ P.shortSet G L d i)
    (e : (P.virtuals G R).Adj x y) :
    across (P.longSet G L d i) (P.shortSet G L d i) (x,y) := by
  rw [P.both_sides] at hx
  obtain ⟨v, _, rfl⟩ := mem_map.mp hx
  rcases P.virtuals_adj G R e with ⟨j, a, b, eq, rfl, _⟩ | ⟨j, a, b, rfl, eq, _⟩
  · have same := P.separate G L d _ _ _ _ eq
    subst j
    rw [eq]
    exact .inl ⟨(P.mem_longSet G i _).mpr ⟨_, rfl⟩, (P.mem_shortSet G i _).mpr ⟨_, rfl⟩⟩
  · have same := P.separate G L d _ _ _ _ eq
    subst j
    rw [eq]
    exact .inr ⟨(P.mem_shortSet G i _).mpr ⟨_, rfl⟩, (P.mem_longSet G i _).mpr ⟨_, rfl⟩⟩

variable [Fintype I] [Fintype V]

theorem host_pure (i : I) (z : P.Vertex G L d) (hz : z ∈ P.shortSet G L d i) :
    (P.host G R).neighborFinset z ⊆ P.longSet G L d i := by
  intro y hy
  rcases ((P.host G R).mem_neighborFinset z y).mp hy with base | virtual
  · obtain ⟨w, rfl⟩ := (P.mem_shortSet G i z).mp hz
    exact False.elim base
  · have a := P.virtual_across G R i (mem_union_right _ hz) virtual
    exact (a.resolve_left fun h => Finset.disjoint_left.mp ((P.apart G L d).sep i i) h.1 hz).2

theorem host_cover (i : I) (x : P.Vertex G L d)
    (hx : x ∈ P.longSet G L d i ∪ P.shortSet G L d i) (y : P.Vertex G L d)
    (e : (P.host G R).Adj x y)
    (miss : ¬ across (P.longSet G L d i) (P.shortSet G L d i) (x,y)) :
    x ∈ P.longSet G L d i ∧ y ∈ (P.base G L d).neighborFinset x := by
  rcases e with base | virtual
  · refine ⟨(mem_union.mp hx).resolve_right ?_, ((P.base G L d).mem_neighborFinset x y).mpr base⟩
    intro hz
    obtain ⟨w, rfl⟩ := (P.mem_shortSet G i x).mp hz
    exact base
  · exact (miss (P.virtual_across G R i hx virtual)).elim

end
end TotalColoring.Host.Parts
