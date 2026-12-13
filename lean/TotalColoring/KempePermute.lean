import TotalColoring.LateComplete

/-! A family of local permutations recolors the edges when the two
ends of every edge agree on its new color. This also permutes the
missing colors at each vertex. -/

namespace TotalColoring.Kempe

open Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} {G : SimpleGraph V} (A : Classes G C) (f : V → Equiv.Perm C)

def Consistent := ∀ {x y c}, A.edge c x y → f x c = f y c

variable (h : Consistent A f)

include h in
theorem moved_edge {x y : V} {c : C} (e : A.edge ((f x).symm c) x y) :
    A.edge ((f y).symm c) y x := by
  have eq := h e
  rw [Equiv.apply_symm_apply] at eq
  rw [eq, Equiv.symm_apply_apply]
  exact A.symm e

def recolor (h : Consistent A f) : Classes G C where
  edge c x y := A.edge ((f x).symm c) x y
  sub e := A.sub e
  symm e := moved_edge A f h e
  unique e d := A.unique e d
  color {_ _ x _} e g := (f x).symm.injective (A.color e g)

theorem recolor_covers (full : A.covers) : (recolor A f h).covers := by
  intro x y adj
  obtain ⟨c, hc⟩ := full x y adj
  refine ⟨f x c, ?_⟩
  change A.edge ((f x).symm (f x c)) x y
  rwa [Equiv.symm_apply_apply]

theorem recolor_free (c : C) (x : V) :
    (recolor A f h).free (f x c) x ↔ A.free c x := by
  change A.free ((f x).symm (f x c)) x ↔ _
  rw [Equiv.symm_apply_apply]

def flipBy (b : Bool) : Equiv.Perm Bool where
  toFun i := i ^^ b
  invFun i := i ^^ b
  left_inv i := by cases b <;> cases i <;> rfl
  right_inv i := by cases b <;> cases i <;> rfl

variable {I : Type} (pair : C ≃ I × Bool) (t : I → V → Bool)

def action (x : V) : Equiv.Perm C where
  toFun c := pair.symm ((pair c).1, flipBy (t (pair c).1 x) (pair c).2)
  invFun c := pair.symm ((pair c).1, flipBy (t (pair c).1 x) (pair c).2)
  left_inv c := by
    simp only [Equiv.apply_symm_apply]
    have eq (b i : Bool) : flipBy b (flipBy b i) = i := (flipBy b).left_inv i
    rw [eq, Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv c := by
    simp only [Equiv.apply_symm_apply]
    have eq (b i : Bool) : flipBy b (flipBy b i) = i := (flipBy b).left_inv i
    rw [eq, Prod.mk.eta, Equiv.symm_apply_apply]

theorem action_apply (x : V) (c : C) :
    pair (action pair t x c) = ((pair c).1, flipBy (pair c).2 (t (pair c).1 x)) := by
  simp only [action, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  exact Prod.ext rfl (Bool.xor_comm _ _)

theorem action_consistent (agrees : ∀ {x y c}, A.edge c x y → t (pair c).1 x = t (pair c).1 y) :
    Consistent A (action pair t) := by
  intro x y c edge
  apply pair.injective
  rw [action_apply, action_apply, agrees edge]

end
end TotalColoring.Kempe
