import MultiDistribution.Parts

/-! Accumulate the weights from pairwise disjoint sets of representatives. -/

namespace MultiTotal.Distribution

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

def aggregate (a : I → V → V → ℝ) (x y : V) := ∑ i, a i x y

structure Groups (M : Finset V) (B : I → Finset V) : Prop where
  unique : ∀ i j x, x ∈ B i → x ∈ B j → i = j
  regular : ∀ x, x ∈ M ↔ ∀ i, x ∉ B i

structure System (M : Finset V) (B : I → Finset V) (b : V → ℝ)
    (a : I → V → V → ℝ) (m : V → ℝ) (δ : ℝ) : Prop extends Groups M B where
  parts : ∀ i, Pairs (B i) b (a i)
  small : δ ≤ 1/2
  nn : ∀ x, 0 ≤ m x
  individual : ∀ i, ∀ x ∈ B i, m x ≤ δ
  mass : ∀ i, 2 * δ ≤ ∑ x ∈ B i, m x
  large : ∀ i, ∀ x ∈ B i, 1 - δ ≤ b x

namespace System

variable {M : Finset V} {B : I → Finset V} {b : V → ℝ} {a : I → V → V → ℝ}
  {m : V → ℝ} {δ : ℝ} (h : System M B b a m δ)

theorem crossing_sum (a : I → V → V → ℝ) (S : Finset V) :
    crossing (aggregate a) S = ∑ i, crossing (a i) S := by
  unfold crossing aggregate
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun x _ => sum_comm

include h

theorem nonneg (x y : V) : 0 ≤ aggregate a x y :=
  sum_nonneg fun i _ => (h.parts i).nn x y

theorem symm (x y : V) : aggregate a x y = aggregate a y x :=
  sum_congr rfl fun i _ => (h.parts i).sym x y

theorem diagonal (x : V) : aggregate a x x = 0 :=
  sum_eq_zero fun i _ => (h.parts i).diag x

theorem supported {x y : V} (ne : aggregate a x y ≠ 0) :
    ∃ i, a i x y ≠ 0 ∧ x ∈ B i ∧ y ∈ B i := by
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact ⟨i,nz,(h.parts i).support x y nz⟩

theorem reg {x : V} (hx : x ∈ M) : ∑ y, aggregate a x y = 0 := by
  unfold aggregate
  rw [sum_comm]
  exact sum_eq_zero fun i _ => (h.parts i).off ((h.regular x).mp hx i)

theorem rep (i : I) {x : V} (hx : x ∈ B i) : ∑ y, aggregate a x y = b x := by
  unfold aggregate
  rw [sum_comm,sum_eq_single i]
  · exact (h.parts i).total x hx
  · intro j _ ne
    exact (h.parts j).off fun hj => ne (h.unique j i x hj hx)
  · simp

theorem cut (S : Finset V) (i : I) : crossing (a i) S ≤ crossing (aggregate a) S := by
  rw [crossing_sum]
  exact single_le_sum (f := fun j => crossing (a j) S)
    (fun j _ => (h.parts j).nonneg S) (mem_univ i)

theorem two (S : Finset V) {i j : I} (ne : i ≠ j) :
    crossing (a i) S + crossing (a j) S ≤ crossing (aggregate a) S := by
  rw [crossing_sum]
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset I))
    (f := fun k => crossing (a k) S) (fun k _ _ => (h.parts k).nonneg S)
  simpa [ne] using sub

theorem cut_nonneg (S : Finset V) : 0 ≤ crossing (aggregate a) S := by
  rw [crossing_sum]
  exact sum_nonneg fun i _ => (h.parts i).nonneg S

omit [Fintype I] in
theorem misses {S T : Finset V} (sub : T ⊆ S) : ∑ x ∈ T, m x ≤ ∑ x ∈ S, m x :=
  sum_le_sum_of_subset_of_nonneg sub fun x _ _ => h.nn x

end System
end
end MultiTotal.Distribution
