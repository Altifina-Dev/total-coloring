import MultiGrouped.Block
import MultiGrouped.PlanSites

/-! Regular vertices are either exterior or in the padded parts.
Only exterior vertices may be assigned to a home group. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}

namespace Packing

variable (B : Packing C G μ d θ)

def outer (P : Parts I V) (x : V ⊕ U) := ∃ y, P.exterior y ∧ x = .inl y

omit [Fintype E] in
theorem outer_off {x : V ⊕ U} (h : outer P x) : ¬ C.inside x := by
  rintro ⟨j,y,hy,rfl⟩
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨i,_,hi⟩ := C.index hy
  exact hu i (Sum.inl.inj eq ▸ hi)

variable [Fintype V] [Fintype J]

def sites (U : Type) [Fintype U] : Division.Sites (B.Point U) J where
  ix := B.ix
  side := B.side
  exterior := univ.filter fun z => ∃ y, P.exterior y ∧ B.project (.inl y) = z
  out := by
    intro x hx
    obtain ⟨_,y,hy,rfl⟩ := mem_filter.mp hx
    have h : ¬ C.inside (Sum.inl y : V ⊕ U) := outer_off ⟨y,hy,rfl⟩
    rw [B.outside h]
    rfl

def pad (U : Type) [Fintype U] : Finset (B.Point U) :=
  univ.filter fun z => B.ix z = none ∧ z ∉ (B.sites U).exterior

variable [Fintype U]

theorem mem_exterior (x : B.Point U) :
    x ∈ (B.sites U).exterior ↔ ∃ y, P.exterior y ∧ B.project (.inl y) = x := by
  simp only [sites,mem_filter,mem_univ,true_and]

theorem exterior_iff (y : V) :
    B.project (.inl y) ∈ (B.sites U).exterior ↔ P.exterior y := by
  rw [B.mem_exterior]
  constructor
  · rintro ⟨z,hz,h⟩
    have off : ¬ C.inside (Sum.inl z : V ⊕ U) := outer_off ⟨z,hz,rfl⟩
    exact (Sum.inl.inj (B.isolated off _ h.symm)).symm ▸ hz
  · exact fun h => ⟨y,h,rfl⟩

theorem mem_pad (x : B.Point U) :
    x ∈ B.pad U ↔ B.ix x = none ∧ x ∉ (B.sites U).exterior := by
  simp only [pad,mem_filter,mem_univ,true_and]

theorem pad_iff (x : {x : V ⊕ U // ¬ C.inside x}) :
    Sum.inl x ∈ B.pad U ↔ ¬ outer P x.val := by
  rw [B.mem_pad,B.mem_exterior]
  simp only [ix,true_and,B.regular_iff,outer,eq_comm (a := x.val)]

theorem exterior_unique {x : B.Point U} (hx : x ∈ (B.sites U).exterior) :
    ∃! y, B.project (.inl y) = x := by
  obtain ⟨y,hy,rfl⟩ := (B.mem_exterior x).mp hx
  have off : ¬ C.inside (Sum.inl y : V ⊕ U) := outer_off ⟨y,hy,rfl⟩
  exact ⟨y,rfl,fun _ h => Sum.inl.inj (B.isolated off _ h)⟩

end Packing
end
end MultiTotal.Graph
