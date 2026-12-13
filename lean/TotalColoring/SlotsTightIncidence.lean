import TotalColoring.SlotsTightBoundary

/-!
# Counting conflicts from vertices

Disjoint groups allow us to charge a blocked group to a blocked
vertex and a neighboring group to an endpoint of a boundary edge.
The size bound of two is used only for the maximum boundary degree.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

variable {V C I : Type} {X : I → Type} [DecidableEq V] [DecidableEq C]

omit [DecidableEq V] in
private theorem count_hits {Y : Type} (F : Y → Finset V)
    (apart : ∀ a b v, v ∈ F a → v ∈ F b → a = b)
    (T : Finset Y) (D : Finset V) (hits : ∀ a ∈ T, ∃ v ∈ F a, v ∈ D) :
    T.card ≤ D.card := by
  choose v mem pick using hits
  let g (a : T) : D := ⟨v a.val a.property, pick _ _⟩
  apply card_le_card_of_injective (f := g)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ eq
  have same : v a ha = v b hb := congrArg Subtype.val eq
  exact Subtype.ext (apart a b _ (mem a ha) (same.symm ▸ mem b hb))

variable [Fintype I] [∀ i, Fintype (X i)] [DecidableEq I] [∀ i, DecidableEq (X i)]
    (F : (Σ i, X i) → Finset V) (name : ∀ i, X i → C)
    (out : V → Finset V) (forbid : V → Finset C) {c r m : ℕ}

def part (i : I) := univ.biUnion fun x : X i => F ⟨i, x⟩

def paint (f : ∀ i, Equiv.Perm (X i)) (p : Σ i, X i) := name p.1 (f p.1 p.2)

/-- A pair of vertices creates a conflict if they are in different
groups and each is listed at the boundary of the other. -/
theorem assign_of_vertices
    (apart : ∀ p q v, v ∈ F p → v ∈ F q → p = q) (small : ∀ p, (F p).card ≤ 2)
    (pos : 0 < c) (scale : c ≤ r) (two : 2 ≤ r)
    (size : ∀ i, 4 * r ≤ Fintype.card (X i) ∧ Fintype.card (X i) ≤ 6 * r)
    (cap : ∀ i a, (univ.filter fun s => name i s = a).card ≤ m)
    (few : ∀ v, (forbid v).card ≤ 2 * (out v).card)
    (miss : ∀ i a, ((part F i).filter fun v => a ∈ forbid v).card + 4 * c ≤ Fintype.card (X i))
    (each : ∀ p v, v ∈ F p → 1600 * m * (out v).card ≤ r)
    (all : ∀ i, 128 * m * (∑ v ∈ part F i, (out v).card) ≤ c^2) :
    ∃ f : ∀ i, Equiv.Perm (X i), (∀ p v, v ∈ F p → paint name f p ∉ forbid v) ∧
      ∀ p q x y, p ≠ q → x ∈ F p → y ∈ F q → y ∈ out x → x ∈ out y →
        paint name f p ≠ paint name f q := by
  let ban (p) := (F p).biUnion forbid
  let N (p) := univ.filter fun q => ∃ x ∈ F p, ∃ y ∈ F q, y ∈ out x ∧ x ∈ out y
  let b (p) := ∑ x ∈ F p, (out x).card
  have row (p) : (ban p).card ≤ 2 * b p := by
    unfold b
    rw [mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun v _ => few v)
  have col (i : I) (a : C) :
      (univ.filter fun x : X i => a ∈ ban ⟨i, x⟩).card + 4 * c ≤ Fintype.card (X i) := by
    apply le_trans _ (miss i a)
    apply Nat.add_le_add_right
    apply count_hits (fun x : X i => F ⟨i, x⟩)
    · intro x y v hx hy
      exact eq_of_heq (Sigma.mk.inj (apart _ _ v hx hy)).2
    · intro x hx
      obtain ⟨v, hv, h⟩ := mem_biUnion.mp (mem_filter.mp hx).2
      exact ⟨v, hv, mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, mem_univ _, hv⟩, h⟩⟩
  have symm (p q) (hq : q ∈ N p) : p ∈ N q := by
    obtain ⟨x, hx, y, hy, xy, yx⟩ := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _, y, hy, x, hx, yx, xy⟩
  have degree (p) : (N p).card ≤ b p := by
    apply le_trans _ (card_biUnion_le (s := F p) (t := out))
    apply count_hits F apart
    intro q hq
    obtain ⟨x, hx, y, hy, xy, _⟩ := (mem_filter.mp hq).2
    exact ⟨y, hy, mem_biUnion.mpr ⟨x, hx, xy⟩⟩
  have bound (p) : 800 * m * b p ≤ r := by
    have le := sum_le_sum (s := F p) (fun v hv => each p v hv)
    rw [← mul_sum, sum_const, smul_eq_mul] at le
    have twice := le.trans (Nat.mul_le_mul_right r (small p))
    unfold b
    rw [mul_assoc] at twice ⊢
    omega
  have total (i : I) : 128 * m * (∑ x : X i, b ⟨i, x⟩) ≤ c^2 := by
    have dis : ((univ : Finset (X i)) : Set (X i)).PairwiseDisjoint (fun x => F ⟨i, x⟩) := by
      intro x _ y _ ne
      exact disjoint_left.mpr fun v hx hy => ne (eq_of_heq (Sigma.mk.inj (apart _ _ v hx hy)).2)
    have h := all i
    rw [part, sum_biUnion dis] at h
    exact h
  obtain ⟨f, good, proper⟩ :=
    assign_of_counts name ban N b pos scale two size cap row col symm degree bound total
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨i, x⟩ v hv h
    exact good i x (mem_biUnion.mpr ⟨v, hv, h⟩)
  · rintro ⟨i, a⟩ ⟨j, b⟩ x y ne hx hy xy yx
    exact proper i j a b ne (mem_filter.mpr ⟨mem_univ _, x, hx, y, hy, xy, yx⟩)

end
end TotalColoring.Tight
