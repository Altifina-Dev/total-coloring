import TotalColoring.RestoreDeficit
import TotalColoring.RestoreDraw

/-! Section 5. On an edge between the two sides, a request contributes
one unit to the outgoing count at its source. At the other end the
same edge contributes one unit either to the deficit or to the outgoing
count, according to whether the request was reciprocated. -/

namespace TotalColoring.Restore

open Finset

variable {V : Type} [DecidableEq V]

def across (L Z : Finset V) (e : V × V) :=
  (e.1 ∈ L ∧ e.2 ∈ Z) ∨ (e.1 ∈ Z ∧ e.2 ∈ L)

theorem deficit_sum (R : Finset (V × V)) (S : Finset V) :
    ∑ x ∈ S, deficit R x = (R.filter fun e => e.2 ∈ S ∧ e.swap ∉ R).card := by
  let T := R.filter fun e => e.swap ∉ R
  have row (x : V) : deficit R x = (T.filter fun e => e.2 = x).card := by
    unfold deficit
    congr 1
    ext ⟨y, z⟩
    by_cases hz : z = x <;> simp [T, hz]
  rw [sum_congr rfl (fun x _ => row x), sum_card_fiberwise_eq_card_filter T S Prod.snd]
  congr 1
  ext e
  simp [T, and_left_comm, and_comm]

private def flow (R : Finset (V × V)) (L Z : Finset V) :=
  R.filter fun e => e.1 ∈ L ∧ e.2 ∈ Z

private def oneWay (R : Finset (V × V)) (L Z : Finset V) :=
  (flow R L Z).filter fun e => e.swap ∉ R

private theorem between (R : Finset (V × V)) (L Z : Finset V) :
    (flow R L Z).card + (oneWay R Z L).card =
      (flow R Z L).card + (oneWay R L Z).card := by
  have same : ((flow R L Z).filter fun e => e.swap ∈ R).card =
      ((flow R Z L).filter fun e => e.swap ∈ R).card := by
    apply card_bij (fun e _ => e.swap)
    · intro e he
      simp only [flow, mem_filter] at he ⊢
      exact ⟨⟨he.2, he.1.2.2, he.1.2.1⟩, he.1.1⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · intro e he
      refine ⟨e.swap, ?_, rfl⟩
      simp only [flow, mem_filter] at he ⊢
      exact ⟨⟨he.2, he.1.2.2, he.1.2.1⟩, he.1.1⟩
  have left := card_filter_add_card_filter_not (s := flow R L Z) (fun e => e.swap ∈ R)
  have right := card_filter_add_card_filter_not (s := flow R Z L) (fun e => e.swap ∈ R)
  unfold oneWay
  omega

private theorem side_count (L Z : Finset V) (q : V → ℕ) (R U B : Finset (V × V))
    (sep : Disjoint L Z) (count : ∀ x, (R.filter fun e => e.1 = x).card = q x)
    (cover : ∀ e ∈ R, ¬ across L Z e →
      (e.1 ∈ L ∪ Z → e ∈ U) ∧ (e.2 ∈ L ∪ Z → e ∈ B)) :
    (flow R L Z).card + (oneWay R Z L).card ≤ (∑ x ∈ L, q x) + (∑ x ∈ L, deficit R x) ∧
    (∑ x ∈ L, q x) + (∑ x ∈ L, deficit R x) ≤
      (flow R L Z).card + (oneWay R Z L).card + (U ∩ R).card + (B ∩ R).card := by
  let O := R.filter fun e => e.1 ∈ L
  let T := R.filter fun e => e.2 ∈ L ∧ e.swap ∉ R
  have outgoing : (∑ x ∈ L, q x) = O.card := by
    rw [sum_congr rfl (fun x _ => (count x).symm), sum_card_fiberwise_eq_card_filter R L Prod.fst]
  rw [outgoing, deficit_sum]
  have src : flow R L Z ⊆ O := by
    intro e he
    obtain ⟨hr, hl, _⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hr, hl⟩
  have dst : oneWay R Z L ⊆ T := by
    intro e he
    obtain ⟨hf, rev⟩ := mem_filter.mp he
    obtain ⟨hr, _, hl⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hr, hl, rev⟩
  refine ⟨Nat.add_le_add (card_le_card src) (card_le_card dst), ?_⟩
  have head : O ⊆ flow R L Z ∪ (U ∩ R) := by
    intro e he
    obtain ⟨hr, hl⟩ := mem_filter.mp he
    by_cases h : across L Z e
    · have hz := (h.resolve_right (fun k => disjoint_left.mp sep hl k.1)).2
      exact mem_union_left _ (mem_filter.mpr ⟨hr, hl, hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(cover e hr h).1 (mem_union_left _ hl), hr⟩)
  have tail : T ⊆ oneWay R Z L ∪ (B ∩ R) := by
    intro e he
    obtain ⟨hr, hl, rev⟩ := mem_filter.mp he
    by_cases h : across L Z e
    · have hz := (h.resolve_left (fun k => disjoint_left.mp sep hl k.2)).1
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hr, hz, hl⟩, rev⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(cover e hr h).2 (mem_union_left _ hl), hr⟩)
  have a := (card_le_card head).trans (card_union_le _ _)
  have b := (card_le_card tail).trans (card_union_le _ _)
  change O.card + T.card ≤ _
  omega

theorem imbalance (L Z : Finset V) (q : V → ℕ) (R U B : Finset (V × V))
    (sep : Disjoint L Z) (count : ∀ x, (R.filter fun e => e.1 = x).card = q x)
    (cover : ∀ e ∈ R, ¬ across L Z e →
      (e.1 ∈ L ∪ Z → e ∈ U) ∧ (e.2 ∈ L ∪ Z → e ∈ B)) :
    |((∑ x ∈ L, deficit R x : ℕ) : ℝ) - (∑ x ∈ Z, deficit R x : ℕ) +
      (∑ x ∈ L, q x : ℕ) - (∑ x ∈ Z, q x : ℕ)| ≤ ((U ∩ R).card : ℝ) + (B ∩ R).card := by
  obtain ⟨lo, hi⟩ := side_count L Z q R U B sep count cover
  obtain ⟨lo', hi'⟩ := side_count Z L q R U B sep.symm count (by
    intro e he h
    rw [union_comm]
    exact cover e he (fun cross => h (Or.symm cross)))
  rw [between] at lo hi
  have a := Nat.cast_le (α := ℝ) |>.mpr
    (hi.trans (Nat.add_le_add_right (Nat.add_le_add_right lo' _) _))
  have b := Nat.cast_le (α := ℝ) |>.mpr
    (hi'.trans (Nat.add_le_add_right (Nat.add_le_add_right lo _) _))
  simp only [Nat.cast_add] at a b
  rw [abs_le]
  constructor <;> linarith only [a, b]

theorem Choices.imbalance {S : V → Finset V} {q : V → ℕ} {R : Finset (V × V)}
    (h : Choices S q R) (L Z : Finset V) (U B : Finset (V × V))
    (sep : Disjoint L Z) (cover : ∀ e : V × V, e.2 ∈ S e.1 → ¬ across L Z e →
      (e.1 ∈ L ∪ Z → e ∈ U) ∧ (e.2 ∈ L ∪ Z → e ∈ B)) :
    |((∑ x ∈ L, deficit R x : ℕ) : ℝ) - (∑ x ∈ Z, deficit R x : ℕ) +
      (∑ x ∈ L, q x : ℕ) - (∑ x ∈ Z, q x : ℕ)| ≤ ((U ∩ R).card : ℝ) + (B ∩ R).card :=
  Restore.imbalance L Z q R U B sep h.2 (fun e he => cover e (h.1 e he))

end TotalColoring.Restore
