import MultiDivision.BipBounds

/-! Count the colors with nonzero discrepancy and the fresh colors
used in an exchange, keeping the early palette separate. -/

namespace MultiTotal.Trade

open Finset Bits
open scoped Classical
noncomputable section

variable {C L : Type}

def late (C L : Type) [Fintype L] : Finset (C ⊕ L) :=
  univ.map ⟨Sum.inr,Sum.inr_injective⟩

variable [Fintype L]

@[simp] theorem in_late (i : L) : (Sum.inr i : C ⊕ L) ∈ late C L :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

@[simp] theorem not_late (i : C) : (Sum.inl i : C ⊕ L) ∉ late C L := by
  simp [late]

theorem late_count (P : Finset (C ⊕ L)) (sub : P ⊆ late C L) :
    (univ.filter fun i => Sum.inr i ∈ P).card = P.card := by
  let f : L ↪ C ⊕ L := ⟨Sum.inr,Sum.inr_injective⟩
  have eq : (univ.filter fun i => Sum.inr i ∈ P).map f = P := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub hz)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,rfl⟩
  exact (card_map _).symm.trans (congrArg Finset.card eq)

theorem late_nonzero [Fintype C] (f : C ⊕ L → ℤ) (e : C → ℝ) :
    (((late C L).filter fun i => f i ≠ 0).card : ℝ) ≤
      2 * halfSum e (fun j => f (.inr j)) := by
  have z := late_count _ (filter_subset (fun i => f i ≠ 0) (late C L))
  rw [← z]
  simp only [mem_filter,in_late,true_and]
  have low : (↑(univ.filter fun j => f (.inr j) ≠ 0).card : ℤ) ≤
      ∑ j : L, |f (.inr j)| := by
    rw [card_filter,Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases zero : f (.inr i) = 0
    · simp [zero]
    · rw [ite_eq_left zero,Nat.cast_one]
      exact Int.add_one_le_of_lt (abs_pos.mpr zero)
  have le : ((univ.filter fun j => f (.inr j) ≠ 0).card : ℝ) ≤
      signedMass (fun j => f (.inr j)) := by
    unfold signedMass
    exact_mod_cast low
  have nn : 0 ≤ ∑ c, |e c| := sum_nonneg fun c _ => abs_nonneg _
  unfold halfSum
  linarith only [nn,le]

variable {P Q : Finset (C ⊕ L)} {s t : C ⊕ L → ℤ}

structure Effect (s t : C ⊕ L → ℤ) (P Q : Finset (C ⊕ L)) : Prop where
  left : ∀ i ∈ P, s i = 0 ∧ t i = -2
  right : ∀ i ∈ Q, s i = 0 ∧ t i = 2
  rest : ∀ i, i ∉ P → i ∉ Q → t i = s i

omit [Fintype L] in
theorem Effect.change (h : Effect s t P Q) (i : C ⊕ L) :
    t i = s i ∨ (s i = 0 ∧ |t i| = 2) := by
  by_cases hp : i ∈ P
  · obtain ⟨eq,a⟩ := h.left i hp
    exact Or.inr ⟨eq,by rw [a]; norm_num⟩
  by_cases hq : i ∈ Q
  · obtain ⟨eq,a⟩ := h.right i hq
    exact Or.inr ⟨eq,by rw [a]; norm_num⟩
  exact Or.inl (h.rest i hp hq)

theorem Effect.count (h : Effect s t P Q) (lp : P ⊆ late C L) (lq : Q ⊆ late C L)
    (dis : Disjoint P Q) :
    (univ.filter fun i => t (.inr i) ≠ s (.inr i)).card = P.card + Q.card := by
  rw [← card_union_of_disjoint dis,← late_count _ (union_subset lp lq)]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_union,mem_univ,true_and]
  constructor
  · intro ne
    by_contra! no
    exact ne (h.rest _ no.1 no.2)
  · rintro (hp|hq)
    · have := h.left _ hp
      omega
    · have := h.right _ hq
      omega

end
end MultiTotal.Trade
