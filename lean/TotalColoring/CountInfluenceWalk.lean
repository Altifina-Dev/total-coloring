import TotalColoring.CountWalk

/-! A live walk may reach one endpoint along several paths. Counting the
endpoint only once still bounds its entire contribution for any fixed
list of subsequent rows. Self steps pad a link to the prescribed length. -/

namespace TotalColoring.Selection.RouteCount

open Finset
open scoped Classical
noncomputable section

variable {P : Type} {adj : Row P} {live : P → Prop}

/-- Only the vertices after the starting position must be live. -/
def follows (live : P → Prop) : List (Row P) → P → P → Prop
  | [], x, y => y = x
  | R :: L, x, y => ∃ z ∈ R x, live z ∧ follows live L z y

theorem follows_link [DecidableEq P] {x y z : P} {n : ℕ} {L : List (Row P)}
    (link : Link adj live n x y) (tail : follows live L y z) :
    follows live (List.replicate n (fun v => insert v (adj v)) ++ L) x z := by
  induction n generalizing x with
  | zero =>
    cases link with
    | here => exact tail
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, follows]
    cases link with
    | here hx => exact ⟨_, mem_insert_self _ _, hx, ih (.here hx)⟩
    | step _ edge rest =>
      exact ⟨_, mem_insert_of_mem edge, rest.source, ih rest⟩

variable [Fintype P]

theorem endpoints_le_walk (live : P → Prop) (L T : List (Row P)) (x : P) :
    (∑ y, if follows live L x y then walk live T y else 0) ≤ walk live (L ++ T) x := by
  induction L generalizing x with
  | nil =>
    rw [sum_eq_single x]
    · simp [follows]
    · intro y _ ne
      simp [follows, ne]
    · simp
  | cons R L ih =>
    let term (z y : P) :=
      if live z then (if follows live L z y then walk live T y else 0) else 0
    have nn (z y : P) : 0 ≤ term z y := by
      unfold term
      split_ifs <;> first | exact walk_nn _ _ _ | exact le_rfl
    calc
      _ ≤ ∑ y, ∑ z ∈ R x, term z y := by
        apply sum_le_sum
        intro y _
        split
        next reach =>
          obtain ⟨z, hz, ok, path⟩ := reach
          have one := single_le_sum (f := fun z => term z y) (fun z _ => nn z y) hz
          simpa only [term, ok, path, ite_true] using one
        next => exact sum_nonneg fun z _ => nn z y
      _ ≤ _ := by
        rw [sum_comm, List.cons_append, walk]
        apply sum_le_sum
        intro z _
        by_cases ok : live z
        · simpa only [term, ok, ite_true] using ih z
        · simp [term, ok]

end
end TotalColoring.Selection.RouteCount
