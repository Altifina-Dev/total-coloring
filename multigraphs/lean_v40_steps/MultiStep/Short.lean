import MultiWalk.Actual

/-! Section 9. On a paired core a shortcut can go only to the opposite
side. Normalizing by the larger side mass accommodates unequal totals. -/

namespace MultiTotal.Walk

open Finset Matrix
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype I] (A B : I → Finset V) (b : V → ℝ)

def short : Matrix V V ℝ :=
  Matrix.of fun x y => ∑ i,
    if (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i) then
      b x * b y / max (∑ z ∈ A i, b z) (∑ z ∈ B i, b z)
    else 0

theorem short_nonneg (nn : ∀ x, 0 ≤ b x) (x y : V) : 0 ≤ short A B b x y := by
  rw [short, Matrix.of_apply]
  refine sum_nonneg fun i _ => ?_
  split
  · exact div_nonneg (mul_nonneg (nn x) (nn y))
      (le_max_of_le_left (sum_nonneg fun z _ => nn z))
  exact le_rfl

theorem short_sym : (short A B b)ᵀ = short A B b := by
  ext x y
  simp only [Matrix.transpose_apply, short, Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (b y)]
  split_ifs <;> grind

theorem short_support {x y : V} (nz : short A B b x y ≠ 0) :
    ∃ i, (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i) := by
  by_contra hn
  apply nz
  rw [short, Matrix.of_apply]
  exact sum_eq_zero fun i _ => ite_eq_right fun h => hn ⟨i, h⟩

theorem short_diag (ab : ∀ i, Disjoint (A i) (B i)) (x : V) : short A B b x x = 0 := by
  by_contra nz
  obtain ⟨i, h⟩ := short_support A B b nz
  rcases h with ⟨a, c⟩ | ⟨c, a⟩ <;> exact disjoint_left.mp (ab i) a c

variable [DecidableEq V]

theorem short_outside {x : V} (out : ∀ i, x ∉ A i ∪ B i) (y : V) :
    short A B b x y = 0 := by
  by_contra nz
  obtain ⟨i, h⟩ := short_support A B b nz
  exact out i (mem_union.mpr (h.imp And.left And.left))

variable (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    {i : I} {x y : V}

include dis

theorem short_on (hx : x ∈ A i ∪ B i) (y : V) :
    short A B b x y =
      if (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i) then
        b x * b y / max (∑ z ∈ A i, b z) (∑ z ∈ B i, b z)
      else 0 := by
  rw [short, Matrix.of_apply, sum_eq_single i]
  · split_ifs <;> grind
  · intro j _ ne
    refine ite_eq_right fun h => ?_
    exact disjoint_left.mp (dis j i ne) (mem_union.mpr (h.imp And.left And.left)) hx
  · exact fun h => (h (mem_univ i)).elim

theorem short_cross (hx : x ∈ A i) (hy : y ∈ B i) :
    short A B b x y = b x * b y / max (∑ z ∈ A i, b z) (∑ z ∈ B i, b z) := by
  rw [short_on A B b dis (mem_union_left _ hx), ite_eq_left (Or.inl ⟨hx, hy⟩)]

include ab

theorem short_left (hx : x ∈ A i) (y : V) :
    short A B b x y = if y ∈ B i then
      b x * b y / max (∑ z ∈ A i, b z) (∑ z ∈ B i, b z) else 0 := by
  rw [short_on A B b dis (mem_union_left _ hx)]
  simp [hx, disjoint_left.mp (ab i) hx]

theorem short_right (hx : x ∈ B i) (y : V) :
    short A B b x y = if y ∈ A i then
      b x * b y / max (∑ z ∈ A i, b z) (∑ z ∈ B i, b z) else 0 := by
  rw [short_on A B b dis (mem_union_right _ hx)]
  simp [hx, disjoint_left.mp (ab i).symm hx]

variable [Fintype V]

theorem short_row_left (hx : x ∈ A i) :
    (∑ y, short A B b x y) =
      b x * (∑ y ∈ B i, b y) / max (∑ z ∈ A i, b z) (∑ z ∈ B i, b z) := by
  simp only [short_left A B b ab dis hx, sum_ite_mem, univ_inter, ← sum_div, ← mul_sum]

theorem short_row_right (hx : x ∈ B i) :
    (∑ y, short A B b x y) =
      b x * (∑ y ∈ A i, b y) / max (∑ z ∈ A i, b z) (∑ z ∈ B i, b z) := by
  simp only [short_right A B b ab dis hx, sum_ite_mem, univ_inter, ← sum_div, ← mul_sum]

end
end MultiTotal.Walk
