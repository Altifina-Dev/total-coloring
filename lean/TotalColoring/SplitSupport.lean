import TotalColoring.SplitPieces
import TotalColoring.SplitComponents

/-! A connected test reads only the blocks contributing edges to
that test. Both the number of signs and the sum of the absolute
coefficients are bounded by the internal edge count. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {V W : Type} [DecidableEq V] {R : W → (V × V) → Prop} {A : Finset (V × V)}
    {m d : ℕ}

def within (S : Finset V) (e : V × V) := e.1 ∈ S ∧ e.2 ∈ S

theorem mass_internal (A : Finset (V × V)) (S : Finset V) :
    mass A (within S) = (internal A S).card := by
  apply congrArg (fun U : Finset (V × V) => (U.card : ℝ))
  ext e
  simp [within, internal]

namespace Pieces

variable (D : Pieces R A m)

def uses (S : Finset V) := D.blocks.filter fun b => (internal b S).Nonempty

def scope (b : Finset (V × V)) := if b ∈ D.blocks then b.image Prod.fst else ∅

theorem read (S : Finset V) (b) (h : b ∈ D.uses S) :
    ¬Disjoint S (D.scope b) := by
  rw [scope, ite_eq_left (mem_filter.mp h).1]
  obtain ⟨e, he⟩ := (mem_filter.mp h).2
  obtain ⟨hb, hx, _⟩ := mem_filter.mp he
  exact not_disjoint_iff.mpr ⟨e.1, hx, mem_image_of_mem _ hb⟩

theorem weight (S : Finset V) :
    ∑ b ∈ D.uses S, mass b (within S) ≤ (internal A S).card := by
  rw [← mass_internal]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun b _ _ => mass_nn b _)).trans (D.total _)

theorem scope_bound (le : m ≤ d) (b) : (D.scope b).card ≤ 2 * d := by
  unfold scope
  split
  next hb => exact card_image_le.trans ((D.small _ hb).2.2.trans (by omega))
  next => simp

theorem uses_bound (S : Finset V) : (D.uses S).card ≤ (internal A S).card := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (D.weight S)
  calc
    _ = ∑ _b ∈ D.uses S, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      rw [mass_internal]
      exact_mod_cast (show 1 ≤ (internal b S).card from card_pos.mpr (mem_filter.mp hb).2)

theorem score_eq (f : Finset (V × V) → Bool) (S : Finset V) :
    score D.blocks D.a f (within S) =
      ∑ b ∈ D.uses S, if f b then D.a b (within S) else -D.a b (within S) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro b hb no
  have empty : internal b S = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun h => no (mem_filter.mpr ⟨hb, h⟩))
  have up := D.bound b hb (within S)
  rw [mass_internal, empty, card_empty, Nat.cast_zero, abs_nonpos_iff] at up
  simp only [up, neg_zero, ite_self]

end Pieces
end
end TotalColoring.Split
