import MultiTotal.Linked

/-!
# An empty-set exception to the individual pattern bound

If there are no objects, the quantified nonroot row inequalities allow a
negative d. With two positions in separate blocks, a single root of cost 1
and a nonroot of cost -1 give an empty sum and a negative proposed bound.
The overall bound in `Data.linked_sum` is unaffected.
-/

namespace MultiTotal.Linked

open Finset
open scoped Classical
noncomputable section

def emptyExample : Data Empty 1 where
  p _ := 0
  roots := {0}
  parent _ := 0
  R _ _ _ := False
  u _ _ := 0
  m _ := 1
  d _ := -1
  nn _ := le_rfl
  start := mem_singleton_self _
  earlier i hi := lt_of_le_of_ne (Fin.zero_le i) (fun h => hi (mem_singleton.mpr h.symm))
  unit _ _ _ := ⟨le_rfl, zero_le_one⟩
  root_sum _ _ := by simp
  child_sum _ _ q := nomatch q

/-- Without nonnegativity or a nonempty object space, the second claim of
Lemma 2.8 fails for the partition of two positions into singletons. -/
theorem empty_pattern_exception :
    let D := emptyExample
    let C := id (α := Pos 1)
    (∏ i ∈ firsts C ∩ D.roots, D.m i) * (∏ i ∈ firsts C \ D.roots, D.d i) <
      ∑ x ∈ D.pattern C, D.weight x := by
  dsimp only
  rw [sum_eq_zero (fun x _ => (x 0).elim)]
  have all : firsts (id : Pos 1 → Pos 1) = univ := by
    ext i
    exact iff_of_true ((first_iff _).mpr (fun _ lt => ne_of_lt lt)) (mem_univ _)
  have last : (univ : Finset (Pos 1)) \ {0} = {1} := by
    ext i
    simp
    change i ≠ 0 ↔ i = 1
    exact (show ∀ k : Fin 2, k ≠ 0 ↔ k = 1 by decide) i
  rw [all, show emptyExample.roots = {0} from rfl, last]
  simp [emptyExample]

end
end MultiTotal.Linked
