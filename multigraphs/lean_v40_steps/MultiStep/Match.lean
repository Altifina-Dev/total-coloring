import MultiStep.Short
import MultiStep.Quotient

/-! Section 9. Complete a matching on the free vertices in each paired
core. A positive entry is either the step along a unique matching name
or a step between opposite free vertices. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (U : Finset E)

def freeMass (x : V) : ℝ := 1 - ∑ y, actual G U 1 x y

theorem freeMass_eq (hm : G.Matching U) (x : V) :
    freeMass G U x = if (G.star U x).Nonempty then 0 else 1 := by
  rw [freeMass, actual_row, div_one]
  split
  next h =>
    have eq := le_antisymm (hm x) (card_pos.mpr h)
    rw [eq, Nat.cast_one, sub_self]
  next h => simp [not_nonempty_iff_eq_empty.mp h]

theorem freeMass_range (hm : G.Matching U) (x : V) :
    0 ≤ freeMass G U x ∧ freeMass G U x ≤ 1 := by
  rw [freeMass_eq G U hm]
  split <;> norm_num

def matchGood (S : Finset V) (x : V) : Prop := x ∈ S → (G.star U x).Nonempty

variable [Fintype I] (A B : I → Finset V) (S : Finset V)

def matchMatrix : Matrix V V ℝ := actual G U 1 + short A B (freeMass G U)

omit [Fintype V] in
private theorem free_actual {x : V} (hx : G.star U x = ∅) (y : V) :
    actual G U 1 x y = 0 := by
  have empty : U ∩ G.bundle x y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨hit, edge⟩ := mem_inter.mp he
    have mem : e ∈ G.star U x := G.mem_star.mpr ⟨hit, (mem_filter.mp edge).2.2.1⟩
    rw [hx] at mem
    exact notMem_empty _ mem
  rw [actual_apply, empty, card_empty, Nat.cast_zero, zero_div]

theorem match_edge (hm : G.Matching U) {x y : V} {e : E}
    (hit : e ∈ U) (edge : e ∈ G.bundle x y) : matchMatrix G U A B x y = 1 := by
  have mem : e ∈ G.star U x := G.mem_star.mpr ⟨hit, (mem_filter.mp edge).2.2.1⟩
  have sub : U ∩ G.bundle x y ⊆ G.star U x := by
    intro f hf
    obtain ⟨inU, inB⟩ := mem_inter.mp hf
    exact G.mem_star.mpr ⟨inU, (mem_filter.mp inB).2.2.1⟩
  have size : (U ∩ G.bundle x y).card = 1 :=
    le_antisymm ((card_le_card sub).trans (hm x))
      (card_pos.mpr ⟨e, mem_inter.mpr ⟨hit, edge⟩⟩)
  have no : freeMass G U x = 0 :=
    (freeMass_eq G U hm x).trans (ite_eq_left ⟨e, mem⟩)
  simp [matchMatrix, actual_apply, size, short, no]

theorem match_support (hm : G.Matching U) (x y : V) (pos : 0 < matchMatrix G U A B x y) :
    (∃! e, e ∈ U ∧ e ∈ G.bundle x y) ∨
      (G.star U x = ∅ ∧ G.star U y = ∅ ∧
        ∃ i, (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i)) := by
  rcases (U ∩ G.bundle x y).eq_empty_or_nonempty with empty | ⟨e, he⟩
  · have nz : short A B (freeMass G U) x y ≠ 0 := by
      simpa only [matchMatrix, Matrix.add_apply, actual_apply, empty, card_empty,
        Nat.cast_zero, zero_div, zero_add] using pos.ne'
    refine Or.inr ⟨?_, ?_, short_support A B _ nz⟩
    · by_contra hx
      have zero := (freeMass_eq G U hm x).trans
        (ite_eq_left (nonempty_iff_ne_empty.mpr hx))
      exact nz (by simp [short, zero])
    · by_contra hy
      have zero := (freeMass_eq G U hm y).trans
        (ite_eq_left (nonempty_iff_ne_empty.mpr hy))
      exact nz (by simp [short, zero])
  · obtain ⟨inU, edge⟩ := mem_inter.mp he
    refine Or.inl ⟨e, ⟨inU, edge⟩, ?_⟩
    rintro f ⟨uf, ef⟩
    exact card_le_one.mp (hm x) f (G.mem_star.mpr ⟨uf, (mem_filter.mp ef).2.2.1⟩)
      e (G.mem_star.mpr ⟨inU, (mem_filter.mp edge).2.2.1⟩)

structure MatchLaw (δ : ℝ) : Prop where
  kernel : Kernel (matchMatrix G U A B)
  diag : ∀ x, matchMatrix G U A B x x = 0
  lower : ∀ x, matchGood G U S x → 1 - δ ≤ ∑ y, matchMatrix G U A B x y
  zero : ∀ x, ¬ matchGood G U S x → ∀ y, matchMatrix G U A B x y = 0
  support : ∀ x y, 0 < matchMatrix G U A B x y →
    (∃! e, e ∈ U ∧ e ∈ G.bundle x y) ∨
      (G.star U x = ∅ ∧ G.star U y = ∅ ∧
        ∃ i, (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i))

variable [DecidableEq V]

theorem match_cross (hm : G.Matching U)
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    {i : I} {x y : V} (hx : x ∈ A i) (hy : y ∈ B i)
    (fx : G.star U x = ∅) (fy : G.star U y = ∅) :
    matchMatrix G U A B x y = 1 / max (∑ z ∈ A i, freeMass G U z)
      (∑ z ∈ B i, freeMass G U z) := by
  rw [matchMatrix, Matrix.add_apply, free_actual G U fx, zero_add, short_cross A B _ dis hx hy,
    freeMass_eq G U hm x, freeMass_eq G U hm y, fx, fy]
  simp

theorem match_law (hm : G.Matching U) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (cover : ∀ x, x ∉ S → ∃ i, x ∈ A i ∪ B i)
    (out : ∀ x ∈ S, ∀ i, x ∉ A i ∪ B i) {δ : ℝ} (dn : 0 ≤ δ)
    (pos : ∀ i, 0 < max (∑ z ∈ A i, freeMass G U z) (∑ z ∈ B i, freeMass G U z))
    (gap : ∀ i, |(∑ z ∈ A i, freeMass G U z) - (∑ z ∈ B i, freeMass G U z)| ≤
      δ * max (∑ z ∈ A i, freeMass G U z) (∑ z ∈ B i, freeMass G U z)) :
    MatchLaw G U A B S δ := by
  have zero (x : V) (bad : ¬ matchGood G U S x) (y : V) :
      matchMatrix G U A B x y = 0 := by
    have live : x ∈ S := by_contra fun hx => bad fun h => (hx h).elim
    have free : G.star U x = ∅ := not_nonempty_iff_eq_empty.mp fun hit => bad fun _ => hit
    rw [matchMatrix, Matrix.add_apply, free_actual G U free, zero_add,
      short_outside A B _ (out x live)]
  have row (x : V) (good : matchGood G U S x) :
      1 - δ ≤ ∑ y, matchMatrix G U A B x y ∧ (∑ y, matchMatrix G U A B x y) ≤ 1 := by
    have base : ∑ y, actual G U 1 x y = 1 - freeMass G U x := by
      rw [freeMass, sub_sub_cancel]
    simp only [matchMatrix, Matrix.add_apply, sum_add_distrib, base]
    by_cases live : x ∈ S
    · simp only [short_outside A B _ (out x live), sum_const_zero, add_zero,
        freeMass_eq G U hm x, ite_eq_left (good live), sub_zero]
      exact ⟨sub_le_self _ dn, le_rfl⟩
    obtain ⟨i, hi⟩ := cover x live
    obtain ⟨lo, hi'⟩ := freeMass_range G U hm x
    rcases mem_union.mp hi with a | b
    · rw [short_row_left A B _ ab dis a]
      exact row_fraction (pos i) (gap i) lo hi'
    · rw [short_row_right A B _ ab dis b]
      exact row_fraction_rev (pos i) (gap i) lo hi'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun x hx => (row x hx).1, zero, match_support G U A B hm⟩
  · intro x y
    exact add_nonneg (actual_nonneg G U zero_le_one x y)
      (short_nonneg A B _ (fun z => (freeMass_range G U hm z).1) x y)
  · rw [matchMatrix, transpose_add, actual_sym, short_sym]
  · intro x
    by_cases good : matchGood G U S x
    · exact (row x good).2
    simp [zero x good]
  · intro x
    rw [matchMatrix, Matrix.add_apply, actual_diag, short_diag A B _ ab, zero_add]

end
end MultiTotal.Walk
