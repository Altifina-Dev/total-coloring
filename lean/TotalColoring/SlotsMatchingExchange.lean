import TotalColoring.SlotsLargeWalks

/-!
# Exchanging ordered pairs in a matching

The matching sought for the large ordinary cores has to meet many sets of
ordered pairs at once. Inserting a prescribed pair destroys at most two
old pairs at its endpoints. At full capacity we may remove one further
pair. The exchange below allows that extra pair to be fixed in advance.
-/

namespace TotalColoring.PairPacking

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {M D E : Finset (V × V)}

def touch (p q : V × V) : Prop :=
  (p.1 = q.1 ∨ p.2 = q.1) ∨ (p.1 = q.2 ∨ p.2 = q.2)

def Packing (M : Finset (V × V)) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, touch p q → p = q

def blocked (M : Finset (V × V)) (e : V × V) : Finset (V × V) :=
  M.filter fun p => touch p e

theorem blocked_card (pack : Packing M) (e : V × V) :
    (blocked M e).card ≤ 2 := by
  let atEnd (x : V) := M.filter fun p => p.1 = x ∨ p.2 = x
  have one (x : V) : (atEnd x).card ≤ 1 := by
    refine card_le_one_iff.mpr fun {p q} hp hq => pack p (mem_filter.mp hp).1 q
      (mem_filter.mp hq).1 ?_
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    unfold touch
    grind
  have eq : blocked M e = atEnd e.1 ∪ atEnd e.2 := by
    ext
    simp only [blocked, atEnd, mem_union, mem_filter]
    unfold touch
    tauto
  rw [eq]
  exact (card_union_le _ _).trans (Nat.add_le_add (one _) (one _))

theorem conflicts [Fintype V] (E : Finset (V × V)) (p : V × V) :
    (E.filter fun e => touch p e).card ≤ 4 * Fintype.card V := by
  let R (x : V) := univ.image fun y : V => (x, y)
  let C (x : V) := univ.image fun y : V => (y, x)
  have row (x : V) : (R x).card ≤ Fintype.card V := card_image_le.trans_eq (card_univ)
  have col (x : V) : (C x).card ≤ Fintype.card V := card_image_le.trans_eq (card_univ)
  have sub : (E.filter fun e => touch p e) ⊆ (R p.1 ∪ R p.2) ∪ (C p.1 ∪ C p.2) := by
    rintro ⟨x, y⟩ he
    have h := (mem_filter.mp he).2
    simpa [R, C, touch, or_assoc] using h
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (row _) (row _)))
      ((card_union_le _ _).trans (Nat.add_le_add (col _) (col _)))))
  omega

theorem exchange (pack : Packing M) (sub : M ⊆ E) {s : ℕ} (e : V × V) (he : e ∈ E)
    {B : Finset (V × V)} (extra : B ⊆ M) (one : B.card ≤ 1)
    (room : M.card + 1 ≤ s + B.card) :
    let D := blocked M e ∪ B
    D ⊆ M ∧ D.card ≤ 3 ∧ e ∉ M \ D ∧ Packing (insert e (M \ D)) ∧
      insert e (M \ D) ⊆ E ∧ (insert e (M \ D)).card ≤ s := by
  let D := blocked M e ∪ B
  have subD : D ⊆ M := union_subset (filter_subset _ _) extra
  have fresh (p : V × V) (hp : p ∈ M \ D) : ¬touch p e :=
    fun h => (mem_sdiff.mp hp).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, h⟩))
  have new : e ∉ M \ D := fun h => fresh _ h (.inl (.inl rfl))
  refine ⟨subD, (card_union_le _ _).trans (Nat.add_le_add (blocked_card pack _) one),
    new, ?_, insert_subset he (sdiff_subset.trans sub), ?_⟩
  · intro p hp q hq h
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · rfl
    · exfalso
      apply fresh q hq
      unfold touch at *
      grind
    · exact (fresh p hp h).elim
    · exact pack _ (mem_sdiff.mp hp).1 _ (mem_sdiff.mp hq).1 h
  · change (insert e (M \ D)).card ≤ s
    rw [card_insert_of_notMem new]
    have := card_sdiff_add_card_eq_card subD
    have : B.card ≤ D.card := card_le_card subset_union_right
    omega

theorem exchange_count (sub : D ⊆ M) {e : V × V} (new : e ∉ M \ D) (F : Finset (V × V)) :
    (insert e (M \ D) ∩ F).card + (D ∩ F).card =
      (M ∩ F).card + if e ∈ F then 1 else 0 := by
  have eq : ((M \ D) ∩ F) = ((M ∩ F) \ (D ∩ F)) := by
    ext
    simp only [mem_sdiff, mem_inter]
    tauto
  have count : ((M \ D) ∩ F).card + (D ∩ F).card = (M ∩ F).card := by
    rw [eq]
    exact card_sdiff_add_card_eq_card (inter_subset_inter sub (Subset.refl _))
  by_cases h : e ∈ F
  · have step : insert e (M \ D) ∩ F = insert e ((M \ D) ∩ F) := by
      ext y
      simp only [mem_insert, mem_inter]
      grind
    rw [step, card_insert_of_notMem (fun hy => new (mem_inter.mp hy).1), ite_eq_left h]
    omega
  · have step : insert e (M \ D) ∩ F = (M \ D) ∩ F := by
      ext y
      simp only [mem_insert, mem_inter]
      grind
    rw [step, ite_eq_right h, add_zero, count]

end

end TotalColoring.PairPacking
