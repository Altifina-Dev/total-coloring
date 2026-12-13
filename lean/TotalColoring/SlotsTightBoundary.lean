import TotalColoring.SlotsTightAssignment

/-!
# Group exclusions and boundary degrees

A fixed color can forbid several distinguishable slots. For each
group, count the excluded colors first and apply the multiplicity
bound. The same boundary degree bounds both the number of excluded
colors and the number of neighboring groups.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical

variable {C : Type} [DecidableEq C] {c r m : ℕ}

private theorem not_allowed {Y : Type} [Fintype Y] {R : Y → Y → Prop} {x s : Y}
    (hs : s ∈ omitted R x) : ¬R x s := (mem_filter.mp hs).2

private theorem dense_of_counts {Y : Type} [Fintype Y]
    (name : Y → C) (ban : Y → Finset C) (b : Y → ℕ)
    (pos : 0 < c) (scale : c ≤ r) (two : 2 ≤ r) (lower : 4 * r ≤ Fintype.card Y)
    (cap : ∀ a, (univ.filter fun s => name s = a).card ≤ m)
    (few : ∀ x, (ban x).card ≤ 2 * b x)
    (miss : ∀ a, (univ.filter fun x => a ∈ ban x).card + 4 * c ≤ Fintype.card Y)
    (each : ∀ x, 800 * m * b x ≤ r) (all : 128 * m * (∑ x, b x) ≤ c^2) :
    Dense (fun x s => name s ∉ ban x) c r := by
  let R (x s : Y) := name s ∉ ban x
  have row (x : Y) : (omitted R x).card ≤ 2 * m * b x := by
    let fiber (a : C) := univ.filter fun s => name s = a
    have sub : omitted R x ⊆ (ban x).biUnion fiber := by
      intro s hs
      have mem : name s ∈ ban x := of_not_not (not_allowed hs)
      exact mem_biUnion.mpr ⟨_, mem, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    calc
      _ ≤ ∑ a ∈ ban x, (fiber a).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _a ∈ ban x, m := sum_le_sum fun a _ => cap a
      _ = (ban x).card * m := by simp
      _ ≤ 2 * b x * m := Nat.mul_le_mul_right _ (few x)
      _ = _ := by ring
  refine ⟨pos, scale, two, lower, ?_, ?_, ?_⟩
  · intro s
    have eq : (column R s)ᶜ = univ.filter fun x => name s ∈ ban x := by
      ext x
      simp [R, column]
    have h := miss (name s)
    rw [← eq, card_compl] at h
    change 4 * c ≤ (column R s).card
    omega
  · intro x
    apply (row x).trans
    have h := each x
    rw [mul_assoc] at h ⊢
    omega
  · apply (sum_le_sum (s := univ) (fun x _ => row x)).trans
    rw [← mul_sum, mul_assoc]
    rw [mul_assoc] at all
    omega

variable {I : Type} {X : I → Type} [Fintype I] [∀ i, Fintype (X i)]
    [DecidableEq I] [∀ i, DecidableEq (X i)]

/-- The budget b counts boundary incidences, with multiplicity if a
neighbor or color occurs several times. -/
theorem assign_of_counts (name : ∀ i, X i → C) (ban : (Σ i, X i) → Finset C)
    (N : (Σ i, X i) → Finset (Σ i, X i)) (b : (Σ i, X i) → ℕ)
    (pos : 0 < c) (scale : c ≤ r) (two : 2 ≤ r)
    (size : ∀ i, 4 * r ≤ Fintype.card (X i) ∧ Fintype.card (X i) ≤ 6 * r)
    (cap : ∀ i a, (univ.filter fun s => name i s = a).card ≤ m)
    (few : ∀ x, (ban x).card ≤ 2 * b x)
    (miss : ∀ i a, (univ.filter fun x : X i => a ∈ ban ⟨i, x⟩).card + 4 * c ≤ Fintype.card (X i))
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (degree : ∀ x, (N x).card ≤ b x)
    (each : ∀ x, 800 * m * b x ≤ r) (all : ∀ i, 128 * m * (∑ x : X i, b ⟨i, x⟩) ≤ c^2) :
    ∃ f : ∀ i, Equiv.Perm (X i), (∀ i x, name i (f i x) ∉ ban ⟨i, x⟩) ∧
      ∀ i j x y, (⟨i, x⟩ : Σ k, X k) ≠ ⟨j, y⟩ → ⟨j, y⟩ ∈ N ⟨i, x⟩ →
        name i (f i x) ≠ name j (f j y) := by
  apply assign (fun i x s => name i s ∉ ban ⟨i, x⟩) name N
    (c := c) (r := r) _ (fun i => (size i).2) cap symm
  · exact fun x => (Nat.mul_le_mul_left _ (degree x)).trans (each x)
  · intro i
    exact (Nat.mul_le_mul_left _ (sum_le_sum fun x _ => degree ⟨i, x⟩)).trans (all i)
  · intro i
    exact dense_of_counts _ _ (fun x => b ⟨i, x⟩) pos scale two (size i).1
      (cap i) (fun x => few ⟨i, x⟩) (miss i) (fun x => each ⟨i, x⟩) (all i)

end TotalColoring.Tight
