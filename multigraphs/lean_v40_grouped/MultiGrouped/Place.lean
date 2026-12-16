import MultiGrouped.Core
import MultiGrouped.Label

/-! The projection keeps all ungrouped vertices and all new padding
vertices. Distinct shores have disjoint sets of representatives,
including unused representatives. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}

structure Packing (C : Grouping P J) (G : Graph V E) (μ d : ℕ) (θ : ℝ) where
  label : ∀ j, G.Labels (G.keptEdges P) (C.L j) (C.R j) μ d θ

theorem Grouping.packing (C : Grouping P J) (G : Graph V E)
    (mp : 1 ≤ μ) (dp : 0 < d) (tp : 0 < θ) (reg : ∀ x, G.deg x = d)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d)) :
    Nonempty (Packing C G μ d θ) := by
  refine ⟨⟨fun j => Classical.choice (G.labels _ _ _ mp dp tp (C.disjoint j) ?_
    (C.diff G reg j))⟩⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := C.index (j := j) hx
  exact cap i hi x hx'

def Grouping.inside (C : Grouping P J) (x : V ⊕ U) : Prop :=
  ∃ j y, y ∈ C.body j ∧ x = .inl y

namespace Packing

variable (B : Packing C G μ d θ)

abbrev Keys (j : J) := Fin (B.label j).l ⊕ Fin (B.label j).r
abbrev Point (U : Type) := {x : V ⊕ U // ¬ C.inside x} ⊕ (Σ j, B.Keys j)

def project (x : V ⊕ U) : B.Point U :=
  if h : C.inside x then
    .inr ⟨h.choose,(B.label h.choose).f h.choose_spec.choose⟩
  else .inl ⟨x,h⟩

theorem outside {x : V ⊕ U} (h : ¬ C.inside x) :
    B.project x = .inl ⟨x,h⟩ := by simp [project,h]

theorem group {j : J} {x : V} (hx : x ∈ C.body j) :
    B.project (U := U) (.inl x) = .inr ⟨j,(B.label j).f x⟩ := by
  have h : C.inside (Sum.inl x : V ⊕ U) := ⟨j,x,hx,rfl⟩
  have same (i : J) (y : V) (hy : y ∈ C.body i) (e : x = y) :
      (⟨i,(B.label i).f y⟩ : Σ k, B.Keys k) = ⟨j,(B.label j).f x⟩ := by
    subst y
    have ij := C.unique hy hx
    subst i
    rfl
  simp only [project,h,↓reduceDIte]
  exact congrArg Sum.inr (same _ _ h.choose_spec.choose_spec.1
    (Sum.inl.inj h.choose_spec.choose_spec.2))

theorem regular_iff (z : {x : V ⊕ U // ¬ C.inside x}) (x : V ⊕ U) :
    B.project x = .inl z ↔ x = z.val := by
  constructor
  · intro hx
    by_cases h : C.inside x
    · obtain ⟨j,y,hy,rfl⟩ := h
      rw [B.group hy] at hx
      contradiction
    rw [B.outside h] at hx
    exact congrArg Subtype.val (Sum.inl.inj hx)
  · rintro rfl
    exact B.outside z.property

theorem isolated {x : V ⊕ U} (hx : ¬ C.inside x) :
    ∀ z, B.project z = B.project x → z = x := by
  rw [B.outside hx]
  exact fun z => (B.regular_iff _ z).mp

theorem rep_iff (j : J) (t : B.Keys j) (x : V ⊕ U) :
    B.project x = .inr ⟨j,t⟩ ↔ ∃ y ∈ C.body j, x = .inl y ∧ (B.label j).f y = t := by
  constructor
  · intro hx
    by_cases h : C.inside x
    · obtain ⟨k,y,hy,rfl⟩ := h
      rw [B.group hy] at hx
      have eq := Sum.inr.inj hx
      have same : k = j := congrArg Sigma.fst eq
      subst k
      exact ⟨y,hy,rfl,eq_of_heq (Sigma.mk.inj eq).2⟩
    rw [B.outside h] at hx
    contradiction
  · rintro ⟨y,hy,rfl,rfl⟩
    exact B.group hy

theorem distinct {e : E} (he : e ∈ G.keptEdges P) :
    B.project (U := U) (.inl (G.a e)) ≠ B.project (.inl (G.b e)) := by
  intro eq
  by_cases h : C.inside (Sum.inl (G.a e) : V ⊕ U)
  · obtain ⟨j,y,hy,a⟩ := h
    have ha : G.a e ∈ C.body j := (Sum.inl.inj a).symm ▸ hy
    rw [B.group ha] at eq
    obtain ⟨z,hz,b,t⟩ := (B.rep_iff _ _ _).mp eq.symm
    have hb := Sum.inl.inj b
    exact (B.label j).proper e he ha (hb.symm ▸ hz) (by rw [hb,t])
  · exact G.ne e (Sum.inl.inj (B.isolated h _ eq.symm)).symm

end Packing
end
end MultiTotal.Graph
