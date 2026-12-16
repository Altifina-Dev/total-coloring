import MultiStep.Short

/-! Ordinary shortcuts omit the diagonal. The adjustment to the
denominator is one for free matching vertices and zero for reserve mass. -/

namespace MultiTotal.Shortcut

open Finset Matrix
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype I] (A B : I → Finset V) (b : V → ℝ) (k : ℝ)

def clique : Matrix V V ℝ :=
  Matrix.of fun x y => ∑ i,
    if B i = ∅ ∧ x ∈ A i ∧ y ∈ A i ∧ x ≠ y then
      b x * b y / ((∑ z ∈ A i, b z) - k)
    else 0

theorem clique_nonneg (nn : ∀ x, 0 ≤ b x)
    (lower : ∀ i, B i = ∅ → k ≤ ∑ z ∈ A i, b z) (x y : V) :
    0 ≤ clique A B b k x y := by
  rw [clique,Matrix.of_apply]
  refine sum_nonneg fun i _ => ?_
  split
  · rename_i h
    exact div_nonneg (mul_nonneg (nn x) (nn y)) (sub_nonneg.mpr (lower i h.1))
  exact le_rfl

theorem clique_sym : (clique A B b k)ᵀ = clique A B b k := by
  ext x y
  simp only [Matrix.transpose_apply,clique,Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (b y)]
  split_ifs <;> grind

theorem clique_support {x y : V} (nz : clique A B b k x y ≠ 0) :
    ∃ i, B i = ∅ ∧ x ∈ A i ∧ y ∈ A i ∧ x ≠ y := by
  by_contra hn
  apply nz
  rw [clique,Matrix.of_apply]
  exact sum_eq_zero fun i _ => ite_eq_right fun h => hn ⟨i,h⟩

theorem clique_diag (x : V) : clique A B b k x x = 0 := by
  simp [clique]

variable [DecidableEq V]

theorem clique_outside {x : V} (out : ∀ i, x ∉ A i ∪ B i) (y : V) :
    clique A B b k x y = 0 := by
  by_contra nz
  obtain ⟨i,_,hx,_⟩ := clique_support A B b k nz
  exact out i (mem_union_left _ hx)

variable (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    {i : I} {x y : V}

include dis

theorem clique_on (hx : x ∈ A i ∪ B i) (y : V) :
    clique A B b k x y =
      if B i = ∅ ∧ x ∈ A i ∧ y ∈ A i ∧ x ≠ y then
        b x * b y / ((∑ z ∈ A i, b z) - k)
      else 0 := by
  rw [clique,Matrix.of_apply,sum_eq_single i]
  · split_ifs <;> grind
  · intro j _ ne
    refine ite_eq_right fun h => ?_
    exact disjoint_left.mp (dis j i ne) (mem_union_left _ h.2.1) hx
  · exact fun h => (h (mem_univ i)).elim

theorem clique_paired (pair : (B i).Nonempty) (hx : x ∈ A i ∪ B i) (y : V) :
    clique A B b k x y = 0 := by
  rw [clique_on A B b k dis hx]
  exact ite_eq_right fun h => pair.ne_empty h.1

theorem clique_entry (ord : B i = ∅) (hx : x ∈ A i) (hy : y ∈ A i) (ne : x ≠ y) :
    clique A B b k x y = b x * b y / ((∑ z ∈ A i, b z) - k) := by
  rw [clique_on A B b k dis (mem_union_left _ hx),ite_eq_left ⟨ord,hx,hy,ne⟩]

theorem clique_left (ord : B i = ∅) (hx : x ∈ A i) (y : V) :
    clique A B b k x y = if y ∈ (A i).erase x then
      b x * b y / ((∑ z ∈ A i, b z) - k) else 0 := by
  rw [clique_on A B b k dis (mem_union_left _ hx)]
  simp only [ord,hx,mem_erase]
  split_ifs <;> grind

theorem clique_row [Fintype V] (ord : B i = ∅) (hx : x ∈ A i) :
    (∑ y, clique A B b k x y) =
      b x * ((∑ z ∈ A i, b z) - b x) / ((∑ z ∈ A i, b z) - k) := by
  have row : (∑ y ∈ (A i).erase x, b y) = (∑ z ∈ A i, b z) - b x :=
    eq_sub_iff_add_eq.mpr (sum_erase_add _ _ hx)
  simp only [clique_left A B b k dis ord hx,sum_ite_mem,univ_inter,← sum_div,← mul_sum,row]

end
end MultiTotal.Shortcut
