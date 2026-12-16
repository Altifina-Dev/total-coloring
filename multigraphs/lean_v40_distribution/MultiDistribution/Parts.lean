import MultiTotal.Edmonds

/-!
For Lemma 14.4 each grouped core will carry a symmetric matrix
of auxiliary edge weights. We use both orders of each pair with
half the weight on each name. The resulting weight across a cut
can be counted by summing just from the inside to the outside.
-/

namespace MultiTotal.Distribution

open Finset
open scoped Classical
noncomputable section

variable {V I E : Type} [Fintype V] [DecidableEq V]

def crossing (a : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ univ \ S, a x y

structure Pairs (B : Finset V) (b : V → ℝ) (a : V → V → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ a x y
  sym : ∀ x y, a x y = a y x
  diag : ∀ x, a x x = 0
  support : ∀ x y, a x y ≠ 0 → x ∈ B ∧ y ∈ B
  total : ∀ x ∈ B, (∑ y, a x y) = b x
  split : ∀ S ⊆ B, 2 ≤ S.card → 2 ≤ (B \ S).card → 1 ≤ ∑ x ∈ S, ∑ y ∈ B \ S, a x y

namespace Pairs

variable {B : Finset V} {b : V → ℝ} {a : V → V → ℝ} (h : Pairs B b a)
include h

theorem off {x : V} (hx : x ∉ B) : ∑ y, a x y = 0 :=
  sum_eq_zero fun y _ => Classical.byContradiction fun neq => hx (h.support x y neq).1

theorem nonneg (S : Finset V) : 0 ≤ crossing a S :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => h.nn x y

theorem cuts (S : Finset V) (inside : 2 ≤ (B ∩ S).card) (outside : 2 ≤ (B \ S).card) :
    1 ≤ crossing a S := by
  have eq : B \ (B ∩ S) = B \ S := by ext x; simp
  have le := h.split (B ∩ S) inter_subset_left inside (by rwa [eq])
  rw [eq] at le
  refine le.trans ?_
  unfold crossing
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show B ∩ S ⊆ S from inter_subset_right)
    (fun x _ _ => sum_nonneg fun y _ => h.nn x y))
  exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (subset_univ B) (Subset.refl _)) (fun y _ _ => h.nn x y)

theorem one {S : Finset V} {x : V} (single : B ∩ S = {x}) :
    b x ≤ crossing a S := by
  have mem := mem_inter.mp (show x ∈ B ∩ S by rw [single]; simp)
  have eq : ∑ y ∈ univ \ S, a x y = ∑ y, a x y := by
    refine sum_subset (subset_univ _) ?_
    intro y hy out
    have ys : y ∈ S := Classical.byContradiction fun hn => out (mem_sdiff.mpr ⟨hy,hn⟩)
    by_contra ne
    have hxy : y ∈ B ∩ S := mem_inter.mpr ⟨(h.support x y ne).2,ys⟩
    rw [single,mem_singleton] at hxy
    exact ne (hxy ▸ h.diag x)
  rw [← h.total x mem.1,← eq]
  exact single_le_sum (f := fun z => ∑ y ∈ univ \ S, a z y)
    (fun z _ => sum_nonneg fun y _ => h.nn z y) mem.2

theorem last {S : Finset V} {x : V} (single : B \ S = {x}) :
    b x ≤ crossing a S := by
  have eq : B ∩ (univ \ S) = B \ S := by ext y; simp
  have le := h.one (eq.trans single)
  unfold crossing at le ⊢
  rw [show univ \ (univ \ S) = S by ext y; simp,sum_comm] at le
  exact le.trans_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => h.sym y x)

end Pairs
end
end MultiTotal.Distribution
