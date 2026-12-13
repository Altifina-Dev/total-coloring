import TotalColoring.KempePermute
import TotalColoring.BalancePart

/-! Local permutations of a subpalette extend by the identity.
An interval estimate on the changed colors suffices to preserve
both balance properties across the whole palette. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C D : Type} {G : SimpleGraph V} (A : Classes G C) (e : D ↪ C)

def slice : Classes G D where
  edge a := A.edge (e a)
  sub h := A.sub h
  symm h := A.symm h
  unique h k := A.unique h k
  color h k := e.injective (A.color h k)

def extend (f : V → Equiv.Perm D) (x : V) : Equiv.Perm C :=
  (f x).extendDomain (Equiv.ofInjective e e.injective)

variable (f : V → Equiv.Perm D)

theorem extend_inside (x : V) (a : D) : extend e f x (e a) = e (f x a) :=
  Equiv.Perm.extendDomain_apply_image (f x) (Equiv.ofInjective e e.injective) a

theorem extend_outside (x : V) (c : C) (hc : c ∉ Set.range e) : extend e f x c = c :=
  Equiv.Perm.extendDomain_apply_not_subtype (f x) (Equiv.ofInjective e e.injective) hc

theorem extend_consistent (h : Consistent (slice A e) f) : Consistent A (extend e f) := by
  intro x y c edge
  by_cases hc : c ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hc
    rw [extend_inside, extend_inside, h (c := a) edge]
  · rw [extend_outside _ _ _ _ hc, extend_outside _ _ _ _ hc]

variable (h : Consistent (slice A e) f)

def liftChange := recolor A (extend e f) (extend_consistent A e f h)

theorem lift_inside (a : D) :
    used (liftChange A e f h) (e a) = used (recolor (slice A e) f h) a := by
  funext x
  have inv : (extend e f x).symm (e a) = e ((f x).symm a) := by
    apply (extend e f x).symm_apply_eq.mpr
    rw [extend_inside, Equiv.apply_symm_apply]
  change (∃ y, A.edge ((extend e f x).symm (e a)) x y) = _
  rw [inv]
  rfl

theorem lift_outside (c : C) (hc : c ∉ Set.range e) :
    used (liftChange A e f h) c = used A c := by
  funext x
  have inv : (extend e f x).symm c = c :=
    (extend e f x).symm_apply_eq.mpr (extend_outside e f x c hc).symm
  change (∃ y, A.edge ((extend e f x).symm c) x y) = _
  rw [inv]
  rfl

end
end TotalColoring.Kempe
