import MultiGrouped.Padding
import MultiComparison.Numeric

/-! Initial data for one copy, before the temporary divisions.
Virtual and artificial incidences have their own class indices. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

structure Setup (B : Packing C G μ d θ) (S : Support C G H A d) (p : ℕ) where
  plan : Plan (S.graph B) J p
  lab : B.Point U → ↥A → Fin p → Bool
  planned : (B.sites U).Planned (S.graph B) lab d μ plan
  W : Finset F
  virt : ∀ x ∈ B.pad U, ∃ i, ∀ e : ↥A, lab x e i = true ↔ e.val ∈ W
  art : ∀ x, ∃ i, ∀ e, lab x e i = false
  N : ℕ
  j : ℕ
  g : ℝ
  b : ℝ
  η : ℝ
  β : ℝ

namespace Setup

variable (R : Setup B S p)

def frame : Frame R.plan Unit where
  tag _ := ()
  A := univ
  pad := B.pad U
  virtual := Padding.virtual A R.W
  size i := (C.body i).card
  D := d
  n := R.N*d
  μ := μ
  g := R.g
  ε := 1/Real.log d
  a := R.j*R.b
  l := R.j*(1/Real.log d)
  h := 11*(R.j:ℝ)*μ*R.η*d
  cap := 13*(R.j:ℝ)*μ*R.η*d
  wide := (0.001*R.β/μ)*d
  close := 14*(μ:ℝ)+14

theorem values : R.frame.Values R.N R.j R.b R.η R.β :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reg (x : B.Point U) : x ∈ R.plan.X ∪ R.plan.W ↔ B.ix x = none := by
  rw [R.planned.regular]
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem exterior : (R.plan.X ∪ R.plan.W) \ R.frame.pad = (B.sites U).exterior := by
  change _ \ B.pad U = _
  ext x
  rw [mem_sdiff,R.reg,B.mem_pad]
  have h : x ∈ (B.sites U).exterior → B.ix x = none := (B.sites U).out x
  tauto

theorem pad_sub : R.frame.pad ⊆ R.plan.X := by
  intro x hx
  obtain ⟨a,b⟩ := (B.mem_pad x).mp hx
  exact (mem_union.mp ((R.reg x).mpr a)).resolve_right fun h => b (R.planned.outer h)

theorem part_eq (i : J) (b : Bool) : part R.plan i b = B.shore U i b := by
  rw [R.planned.part]
  ext x
  rw [B.mem_shore,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem block (i : J) : (R.frame.layer R.frame.A R.frame.D).B i = B.block U i := by
  ext x
  rw [R.frame.mem_B,B.mem_block]
  constructor
  · rintro ⟨h,e⟩
    exact (R.planned.cell x h).symm.trans e
  intro h
  have off : x ∉ R.plan.W := by
    intro hit
    have := (R.reg x).mp (mem_union_right _ hit)
    exact (show some i ≠ (none : Option J) by simp) (h.symm.trans this)
  exact ⟨off,(R.planned.cell x off).trans h⟩

theorem regular (x : B.Point U) (hx : x ∈ R.plan.X ∪ R.plan.W) :
    ((S.graph B).star R.frame.A x).card = d := by
  rcases x with x | x
  · exact S.regular B x
  · have := (R.reg _).mp hx
    contradiction

end Setup
end
end MultiTotal.Graph
