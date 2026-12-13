import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! Section 5. Use disjoint equal buckets of available neighbors.
The unused remainder has size less than q, leaving enough choices
in each bucket for the desired bound on a single choice. -/

namespace TotalColoring.Restore

open Finset

theorem buckets {V : Type} [DecidableEq V] (S : Finset V) (q : ℕ) {b : ℝ}
    (pos : 0 < b) (room : b + q ≤ S.card) :
    ∃ U : Fin q → Finset V,
      (∀ i, U i ⊆ S ∧ (U i).Nonempty ∧ 1 / ((U i).card : ℝ) ≤ q / b) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) := by
  by_cases zero : q = 0
  · subst q
    exact ⟨fun _ => ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have qp := Nat.pos_of_ne_zero zero
  let k := S.card / q
  have used : q * k ≤ S.card := Nat.mul_div_le _ _
  have bound : S.card ≤ q + q * k := by
    have eq := Nat.mod_add_div S.card q
    have rem := Nat.mod_lt S.card qp
    unfold k
    omega
  have cap : b ≤ (q : ℝ) * k := by
    have le : (S.card : ℝ) ≤ q + (q : ℝ) * k := by exact_mod_cast bound
    linarith only [room, le]
  have kp : 0 < (k : ℝ) := by
    by_contra no
    exact pos.not_ge (cap.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp no)))
  obtain ⟨embed⟩ : Nonempty ((Fin q × Fin k) ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
      exact used)
  let pick (i : Fin q) (j : Fin k) := (embed (i, j)).val
  have same {i i' : Fin q} {j j' : Fin k} (h : pick i j = pick i' j') : (i, j) = (i', j') :=
    embed.injective (Subtype.ext h)
  let U (i : Fin q) := univ.image (pick i)
  have size (i : Fin q) : (U i).card = k := by
    have inj : Function.Injective (pick i) := fun _ _ h => congrArg Prod.snd (same h)
    unfold U
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  refine ⟨U, ?_, ?_⟩
  · intro i
    refine ⟨?_, card_pos.mp ((Nat.cast_pos.mp kp).trans_eq (size i).symm), ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact (embed (i, j)).property
    · rw [size, div_le_div_iff₀ kp pos, one_mul]
      exact cap
  · intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, h⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst (same h.symm))

end TotalColoring.Restore
