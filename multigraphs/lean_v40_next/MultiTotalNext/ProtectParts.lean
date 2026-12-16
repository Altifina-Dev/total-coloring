import MultiTotalNext.RoundReads

/-! The second selection only needs singleton tests and one test per
undersized part. Their incidence is at most two at each vertex. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} (L : Finset V) (S : I → Finset V)

def bucket : ↥L ⊕ I → Finset V
  | .inl v => {v.val}
  | .inr i => S i

def weight (j : ↥L ⊕ I) (y : V) : ℝ := if y ∈ bucket L S j then 1 else 0

theorem bucket_sub (sub : ∀ i, S i ⊆ L) (j : ↥L ⊕ I) : bucket L S j ⊆ L := by
  cases j with
  | inl v => exact singleton_subset_iff.mpr v.property
  | inr i => exact sub i

theorem unit_weight (j : ↥L ⊕ I) (y : V) :
    0 ≤ weight L S j y ∧ weight L S j y ≤ 1 := by
  unfold weight
  split <;> norm_num

theorem bucket_size [Fintype V] {d : ℕ} (hd : 2 ≤ d) (size : ∀ i, (S i).card ≤ d)
    (j : ↥L ⊕ I) : (univ.filter fun y => weight L S j y ≠ 0).card ≤ d := by
  have eq : (univ.filter fun y => weight L S j y ≠ 0) = bucket L S j := by
    ext y
    simp [weight]
  rw [eq]
  cases j with
  | inl v => rw [bucket,card_singleton]; omega
  | inr i => exact size i

theorem bucket_count [Fintype I] (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (y : V) : (univ.filter fun j => weight L S j y ≠ 0).card ≤ 2 := by
  let A := univ.filter fun v : ↥L => v.val = y
  let B := univ.filter fun i => y ∈ S i
  have a : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv u hu
    exact Subtype.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm)
  have b : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact disjoint_left.mp (sep i j ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have sub : (univ.filter fun j => weight L S j y ≠ 0) ⊆
      (A.image Sum.inl ∪ B.image Sum.inr : Finset (↥L ⊕ I)) := by
    intro j hj
    cases j with
    | inl v =>
      apply mem_union_left
      refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simpa [weight,bucket,eq_comm] using (mem_filter.mp hj).2
    | inr i =>
      apply mem_union_right
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      by_contra outside
      exact (mem_filter.mp hj).2 (by simp [weight,bucket,outside])
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans a) (card_image_le.trans b)))

end
end MultiTotal.Protect
