import MultiTotalNext.FirstShort
import TotalColoring.SlotsLargeVertex

/-! Greedy independent pairs from the number of ordered gaps. For
one part a used vertex can rule out either coordinate. On disjoint
sides it can only rule out the coordinate on its own side. -/

namespace MultiTotal.Slots

open Finset TotalColoring
open scoped Classical

variable {V E : Type} (G : Graph V E) [DecidableRel G.underlying.Adj]

private theorem fresh_pairs (A B : Finset V) {t : ℕ}
    (fresh : ∀ L R : Finset V, L ⊆ A → R ⊆ B → L.card < t → R.card < t →
      ∃ z ∈ G.gaps A B, z.1 ∉ L ∪ R ∧ z.2 ∉ L ∪ R) :
    ∃ e : Fin t × Bool ↪ V, ∀ i, (e (i,false),e (i,true)) ∈ G.gaps A B := by
  induction t with
  | zero =>
    exact ⟨⟨fun z => Fin.elim0 z.1,fun z => Fin.elim0 z.1⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,good⟩ := ih (fun L R hl hr a b =>
      fresh L R hl hr (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b))
    let used (b : Bool) := univ.image fun i => e (i,b)
    have count (b) : (used b).card < n+1 :=
      Nat.lt_succ_of_le (card_image_le.trans (by simp))
    have left : used false ⊆ A := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp (good i)).1).1
    have right : used true ⊆ B := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp (good i)).1).2
    obtain ⟨⟨x,y⟩,gap,offx,offy⟩ := fresh _ _ left right (count false) (count true)
    have xy : x ≠ y := (mem_filter.mp gap).2.1
    let a (b : Bool) := if b then y else x
    have inj : Function.Injective a := by
      intro b c h
      cases b <;> cases c
      · rfl
      · exact (xy h).elim
      · exact (xy h.symm).elim
      · rfl
    have off (b : Bool) (i : Fin n) (c : Bool) : a b ≠ e (i,c) := by
      have inside : e (i,c) ∈ used false ∪ used true := by
        cases c
        · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      intro eq
      rw [← eq] at inside
      cases b
      · exact offx inside
      · exact offy inside
    let g : Fin (n+1) → Bool → V := Fin.cons a (fun i b => e (i,b))
    have unique : Function.Injective (fun z : Fin (n+1) × Bool => g z.1 z.2) := by
      rintro ⟨i,b⟩ ⟨j,c⟩ eq
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [g,Fin.cons_zero,Fin.cons_succ] at eq
      · rw [inj eq]
      · exact (off _ _ _ eq).elim
      · exact (off _ _ _ eq.symm).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective eq)
        rfl
    refine ⟨⟨_,unique⟩,?_⟩
    intro i
    change (g i false,g i true) ∈ _
    cases i using Fin.cases with
    | zero => simpa [g,a] using gap
    | succ i => simpa only [g,Fin.cons_succ] using good i

theorem ordinary_pairs (S : Finset V) {t : ℕ}
    (large : 4*t*S.card < (G.gaps S S).card) :
    ∃ M : IndependentPairs G.underlying, M.t = t ∧ M.paired ⊆ S := by
  have fresh (L R : Finset V) (_ : L ⊆ S) (_ : R ⊆ S) (l : L.card < t) (r : R.card < t) :
      ∃ z ∈ G.gaps S S, z.1 ∉ L ∪ R ∧ z.2 ∉ L ∪ R := by
    let D := L ∪ R
    have count : D.card ≤ 2*t := (card_union_le L R).trans (by omega)
    have cost : ((D ×ˢ S) ∪ (S ×ˢ D)).card ≤ 4*t*S.card := by
      refine (card_union_le _ _).trans ?_
      rw [card_product,card_product,mul_comm S.card]
      exact (Nat.add_le_add (Nat.mul_le_mul_right _ count)
        (Nat.mul_le_mul_right _ count)).trans_eq (by ring)
    obtain ⟨z,hz,off⟩ := exists_mem_notMem_of_card_lt_card (cost.trans_lt large)
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨z,hz,fun h => off (mem_union_left _ (mem_product.mpr ⟨h,y⟩)),
      fun h => off (mem_union_right _ (mem_product.mpr ⟨x,h⟩))⟩
  obtain ⟨e,ok⟩ := fresh_pairs G S S fresh
  let M : IndependentPairs G.underlying := ⟨t,e,fun i => (mem_filter.mp (ok i)).2.2⟩
  refine ⟨M,rfl,?_⟩
  intro x hx
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hx
  have pair := mem_product.mp (mem_filter.mp (ok i)).1
  cases b
  · exact pair.1
  · exact pair.2

theorem paired_pairs (A B : Finset V) {t : ℕ} (dis : Disjoint A B)
    (large : t*(A.card+B.card) < (G.gaps A B).card) :
    ∃ (a : Fin t ↪ ↥A) (b : Fin t ↪ ↥B), ∀ i, ¬G.underlying.Adj (a i).val (b i).val := by
  have fresh (L R : Finset V) (left : L ⊆ A) (right : R ⊆ B)
      (l : L.card < t) (r : R.card < t) :
      ∃ z ∈ G.gaps A B, z.1 ∉ L ∪ R ∧ z.2 ∉ L ∪ R := by
    have cost : ((L ×ˢ B) ∪ (A ×ˢ R)).card ≤ t*(A.card+B.card) := by
      refine (card_union_le _ _).trans ?_
      rw [card_product,card_product]
      exact (Nat.add_le_add (Nat.mul_le_mul_right _ l.le)
        (Nat.mul_le_mul_left _ r.le)).trans_eq (by ring)
    obtain ⟨z,hz,off⟩ := exists_mem_notMem_of_card_lt_card (cost.trans_lt large)
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hz).1
    refine ⟨z,hz,?_,?_⟩
    · intro h
      rcases mem_union.mp h with hx | hx
      · exact off (mem_union_left _ (mem_product.mpr ⟨hx,y⟩))
      · exact disjoint_left.mp dis x (right hx)
    · intro h
      rcases mem_union.mp h with hy | hy
      · exact disjoint_left.mp dis (left hy) y
      · exact off (mem_union_right _ (mem_product.mpr ⟨x,hy⟩))
  obtain ⟨e,ok⟩ := fresh_pairs G A B fresh
  have inside (i) := mem_product.mp (mem_filter.mp (ok i)).1
  let a : Fin t ↪ ↥A := ⟨fun i => ⟨e (i,false),(inside i).1⟩,fun _ _ h =>
    congrArg Prod.fst (e.injective (congrArg Subtype.val h))⟩
  let b : Fin t ↪ ↥B := ⟨fun i => ⟨e (i,true),(inside i).2⟩,fun _ _ h =>
    congrArg Prod.fst (e.injective (congrArg Subtype.val h))⟩
  exact ⟨a,b,fun i => (mem_filter.mp (ok i)).2.2⟩

end MultiTotal.Slots
