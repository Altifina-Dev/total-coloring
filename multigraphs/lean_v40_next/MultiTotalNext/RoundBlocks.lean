import MultiTotalNext.RoundSets
import TotalColoring.SplitSelect

/-!
# Choosing signs on short even sets

Use v66 SplitSelect on the simple support graph and on blocks of named
edges from SplitPieces. A block reads a test only through the edges whose
two endpoints belong to the test. This adapts SplitSupport and SplitControl.
-/

namespace MultiTotal.Factor

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V W E : Type} {R : W → E → Prop} {A : Finset E} {m d k N : ℕ} {s : ℝ}
    (G : Graph V E) (D : Pieces R A m)

def uses (S : Finset V) := D.blocks.filter fun b => (part G b S).Nonempty

def scope (b : Finset E) := if b ∈ D.blocks then b.image G.a else ∅

theorem read (S : Finset V) (b) (h : b ∈ uses G D S) :
    ¬Disjoint S (scope G D b) := by
  rw [scope, ite_eq_left (mem_filter.mp h).1]
  obtain ⟨e, he⟩ := (mem_filter.mp h).2
  obtain ⟨hb, hx, _⟩ := mem_filter.mp he
  exact not_disjoint_iff.mpr ⟨G.a e, hx, mem_image_of_mem _ hb⟩

theorem weight (S : Finset V) :
    ∑ b ∈ uses G D S, mass b (inSet G S) ≤ (part G A S).card := by
  rw [← mass_part]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun b _ _ => mass_nn b _)).trans (D.total _)

theorem scope_bound (le : m ≤ d) (b) : (scope G D b).card ≤ 2 * d := by
  unfold scope
  split
  next hb => exact card_image_le.trans ((D.small _ hb).2.2.trans (by omega))
  next => simp

theorem uses_bound (S : Finset V) : (uses G D S).card ≤ (part G A S).card := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (weight G D S)
  calc
    _ = ∑ _b ∈ uses G D S, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      rw [mass_part]
      exact_mod_cast (show 1 ≤ (part G b S).card from card_pos.mpr (mem_filter.mp hb).2)

theorem score_eq (f : Finset E → Bool) (S : Finset V) :
    score D.blocks D.a f (inSet G S) =
      ∑ b ∈ uses G D S, if f b then D.a b (inSet G S) else -D.a b (inSet G S) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro b hb no
  have empty : part G b S = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun h => no (mem_filter.mpr ⟨hb, h⟩))
  have up := D.bound b hb (inSet G S)
  rw [mass_part, empty, card_empty, Nat.cast_zero, abs_nonpos_iff] at up
  simp only [up, neg_zero, ite_self]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem control (reg : ∀ x, (G.star A x).card = k) (le : k ≤ d)
    (hd : 4 ≤ d) (one : 1 ≤ s) (scale : s ^ 4 = k) (pos : 0 < m) (tiny : m ≤ d)
    (rate : 10 * Real.log d + 2 ≤ s ^ 2 / (2 * m)) :
    ∃ f : Finset E → Bool, ∀ S ∈ connectedTests (G.view A) N,
      |score D.blocks D.a f (inSet G S)| ≤ s ^ 3 * S.card := by
  let a (S : Finset V) (b : Finset E) := D.a b (inSet G S)
  have size (S) : (uses G D S).card ≤ d * S.card :=
    (uses_bound G D S).trans ((part_cap G A reg S).trans (Nat.mul_le_mul_right _ le))
  have small (S b) (hb : b ∈ uses G D S) : |a S b| ≤ m := by
    have old := (mem_filter.mp hb).1
    refine le_trans (D.bound _ old (inSet G S)) ?_
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (D.small _ old).2.2)
  have total (S) : ∑ b ∈ uses G D S, |a S b| ≤ s ^ 4 * S.card := by
    rw [scale]
    refine le_trans (sum_le_sum fun b hb => D.bound b (mem_filter.mp hb).1 (inSet G S))
      ((weight G D S).trans ?_)
    exact_mod_cast part_cap G A reg S
  obtain ⟨f, good⟩ := select (N := N) (G.view A)
    (fun x => (view_degree G A x).trans ((reg x).le.trans le)) hd rate one
    (by positivity) (uses G D) a (scope G D) (scope_bound G D tiny)
    (read G D) size small total
  exact ⟨f, fun S hs => by rw [score_eq G D]; exact good S hs⟩

end
end MultiTotal.Factor
