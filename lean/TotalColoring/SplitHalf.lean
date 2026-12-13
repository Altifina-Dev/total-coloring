import TotalColoring.SplitEven
import TotalColoring.SplitSparse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Decompose the incidence set into short even pieces and a sparse
remainder. The signed deviation of a test is additive over disjoint
pieces, and complementation reverses its sign. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {E W : Type} [DecidableEq E]

def mass (A : Finset E) (p : E → Prop) : ℝ := (A.filter p).card

def deviation (A U : Finset E) (p : E → Prop) := mass U p - mass A p / 2

def Half (R : W → E → Prop) (A U : Finset E) :=
  U ⊆ A ∧ ∀ x, 2 * deg R U x = deg R A x

variable {A U B T : Finset E} {R : W → E → Prop}

omit [DecidableEq E] in
theorem mass_nn (A : Finset E) (p : E → Prop) : 0 ≤ mass A p := Nat.cast_nonneg _

omit [DecidableEq E] in
theorem mass_mono (sub : U ⊆ A) (p : E → Prop) : mass U p ≤ mass A p :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter p sub))

theorem mass_union (sep : Disjoint A B) (p : E → Prop) :
    mass (A ∪ B) p = mass A p + mass B p := by
  rw [mass, filter_union, card_union_of_disjoint
    (sep.mono (filter_subset _ _) (filter_subset _ _)), Nat.cast_add]
  rfl

theorem deg_union (R : W → E → Prop) (sep : Disjoint A B) (x : W) :
    deg R (A ∪ B) x = deg R A x + deg R B x := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))]

omit [DecidableEq E] in
theorem dev_bound (sub : U ⊆ A) (p : E → Prop) :
    |deviation A U p| ≤ mass A p / 2 := by
  unfold deviation
  have up := mass_mono sub p
  have low := mass_nn U p
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Half.union (hu : Half R A U) (ht : Half R B T) (sep : Disjoint A B) :
    Half R (A ∪ B) (U ∪ T) := by
  refine ⟨union_subset_union hu.1 ht.1, fun x => ?_⟩
  rw [deg_union _ (sep.mono hu.1 ht.1), deg_union _ sep, mul_add, hu.2, ht.2]

theorem apart_diff (A U : Finset E) : Disjoint U (A \ U) :=
  disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h

theorem Half.flip (hu : Half R A U) : Half R A (A \ U) := by
  refine ⟨sdiff_subset, fun x => ?_⟩
  have eq := deg_union R (apart_diff A U) x
  rw [union_sdiff_of_subset hu.1] at eq
  have := hu.2 x
  omega

theorem dev_flip (sub : U ⊆ A) (p : E → Prop) : deviation A (A \ U) p = -deviation A U p := by
  have eq := mass_union (apart_diff A U) p
  rw [union_sdiff_of_subset sub] at eq
  unfold deviation
  linarith

theorem dev_union (hu : U ⊆ A) (ht : T ⊆ B) (sep : Disjoint A B) (p : E → Prop) :
    deviation (A ∪ B) (U ∪ T) p = deviation A U p + deviation B T p := by
  unfold deviation
  rw [mass_union (sep.mono hu ht), mass_union sep]
  ring

end
end TotalColoring.Split
