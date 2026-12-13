import TotalColoring.SlotsLargeLocal

/-!
# Nonedges in dense neighborhoods of a large ordinary core

Count walks from a set to its complement by the first step. Either the
walk has crossed the cut, or its tail still needs to cross it. This gives
the cut estimate of Section 11. Applied to a neighborhood, every edge
leaving the neighborhood consumes degree that could otherwise go toward
an internal edge.
-/

namespace TotalColoring.LargeCore

open SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Finset V)

noncomputable def cutSize : ℕ :=
  ∑ x ∈ S, (H.neighborFinset x \ S).card

noncomputable def crossing (l : ℕ) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, (H.finsetWalkLength l x y).card

private theorem from_vertex (l : ℕ) (x : V) :
    (∑ y ∈ Sᶜ, (H.finsetWalkLength l x y).card) ≤ (Fintype.card V) ^ l := by
  cases l with
  | zero =>
    have eq (y : V) : (H.finsetWalkLength 0 x y).card = if x = y then 1 else 0 := by
      by_cases h : x = y
      · subst y
        simp [SimpleGraph.finsetWalkLength]
      · simp [SimpleGraph.finsetWalkLength, h]
    simp_rw [eq]
    simp only [pow_zero]
    by_cases h : x ∈ Sᶜ <;> simp [h]
  | succ k =>
    have hdeg (z) : H.degree z ≤ Fintype.card V := (H.degree_lt_card_verts z).le
    calc
      _ ≤ ∑ _y ∈ Sᶜ, Fintype.card V ^ k :=
        sum_le_sum fun y _ => walkCount_le_pow H _ hdeg k x y
      _ = Sᶜ.card * Fintype.card V ^ k := by simp
      _ ≤ _ := (Nat.mul_le_mul_right _ (card_le_univ _)).trans_eq (pow_succ' _ _).symm

private theorem step (l : ℕ) : crossing H S (l + 1) ≤
    Fintype.card V * crossing H S l + cutSize H S * Fintype.card V ^ l := by
  let f (z : V) := ∑ y ∈ Sᶜ, (H.finsetWalkLength l z y).card
  have row (x : V) : (∑ y ∈ Sᶜ, (H.finsetWalkLength (l + 1) x y).card) ≤
      crossing H S l + (H.neighborFinset x \ S).card * Fintype.card V ^ l := by
    simp_rw [Expansion.walk_count_rec]
    rw [sum_comm]
    change (∑ z ∈ H.neighborFinset x, f z) ≤ _
    rw [← sum_inter_add_sum_sdiff (H.neighborFinset x) S f]
    apply Nat.add_le_add
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)
    · calc
        _ ≤ ∑ _z ∈ H.neighborFinset x \ S, Fintype.card V ^ l :=
          sum_le_sum fun z _ => from_vertex H S l z
        _ = _ := by simp
  have all := sum_le_sum (s := S) (fun x _ => row x)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul] at all
  exact all.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ S)) _)

/-- The factor l + 1 counts the possible positions of the first crossing. -/
theorem crossing_bound (l : ℕ) :
    crossing H S (l + 1) ≤ cutSize H S * (l + 1) * (Fintype.card V) ^ l := by
  induction l with
  | zero =>
    have base : crossing H S 0 = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      have ne : x ≠ y := fun eq => mem_compl.mp hy (eq ▸ hx)
      simp [SimpleGraph.finsetWalkLength, ne]
    simpa [base] using step H S 0
  | succ l ih =>
    apply (step H S (l + 1)).trans
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _).trans_eq
    ring

/-- Cancel the power of the order shared by the walk upper and lower bounds. -/
theorem cut_from_walks (t : LargeCoreType) (nonempty : 0 < Fintype.card V)
    (walks : ∀ x y, (Fintype.card V : ℝ) ^ (t.length - 1) / t.j ≤
      ((H.finsetWalkLength t.length x y).card : ℝ)) :
    S.card * Sᶜ.card ≤ cutSize H S * t.length * t.j := by
  have positive : 0 < t.j := lt_of_lt_of_le (by decide : 0 < 3) (t.long.trans t.short)
  have length : t.length - 1 + 1 = t.length := by have := t.long; omega
  let N := Fintype.card V ^ (t.length - 1)
  have count (x y) : N ≤ (H.finsetWalkLength t.length x y).card * t.j := by
    have := (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < t.j)).mp (walks x y)
    exact_mod_cast this
  have many : S.card * Sᶜ.card * N ≤ crossing H S t.length * t.j := by
    unfold crossing
    simp only [sum_mul]
    calc
      _ = ∑ _x ∈ S, ∑ _y ∈ Sᶜ, N := by simp [mul_assoc]
      _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => count x y
  have upper := crossing_bound H S (t.length - 1)
  rw [length] at upper
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by unfold N; positivity)
  exact (many.trans (Nat.mul_le_mul_right _ upper)).trans_eq (by unfold N; ring)

/-- Ordered pairs, with the diagonal excluded. -/
def missingPairs : Finset (V × V) :=
  (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ ¬H.Adj z.1 z.2

theorem missing_bound {d : ℕ} (degree : ∀ x, H.degree x ≤ d) :
    cutSize H S + S.card * S.card ≤
      (missingPairs H S).card + S.card * (d + 1) := by
  have each (x : V) (hx : x ∈ S) :
      (H.neighborFinset x \ S).card + S.card ≤
        (S.filter fun y => x ≠ y ∧ ¬ H.Adj x y).card + (d + 1) := by
    have sub : S ⊆ insert x ((H.neighborFinset x ∩ S) ∪
        (S.filter fun y => x ≠ y ∧ ¬ H.Adj x y)) := by
      intro y hy
      by_cases eq : x = y
      · exact mem_insert.mpr (.inl eq.symm)
      by_cases h : H.Adj x y
      · exact mem_insert.mpr (.inr (mem_union_left _
          (mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, hy⟩)))
      · exact mem_insert.mpr (.inr (mem_union_right _ (mem_filter.mpr ⟨hy, eq, h⟩)))
    have upper := (card_le_card sub).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
    have sum := card_sdiff_add_card_inter (H.neighborFinset x) S
    rw [H.card_neighborFinset_eq_degree] at sum
    have := degree x
    omega
  have all := sum_le_sum (s := S) each
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at all
  unfold missingPairs
  simp only [card_filter, sum_product]
  simpa only [cutSize, card_filter] using all

/-- The order gap and the high-degree bound are written without fractions.
Each qualifying neighborhood contains at least d²/(6j³) unordered nonedges,
or equivalently twice this number of ordered pairs. -/
theorem neighborhood_nonedges {d : ℕ} (t : LargeCoreType)
    (degree : ∀ x, H.degree x ≤ d) (size : d ≤ t.j * (Fintype.card V - d))
    (large : 20 * t.j ^ 3 ≤ d)
    (walks : ∀ x y, (Fintype.card V : ℝ) ^ (t.length - 1) / t.j ≤
      ((H.finsetWalkLength t.length x y).card : ℝ))
    (x : V) (high : 5 * t.j ^ 3 * d ≤ 5 * t.j ^ 3 * H.degree x + d) :
    d ^ 2 ≤ 3 * t.j ^ 3 * (missingPairs H (H.neighborFinset x)).card := by
  let T := H.neighborFinset x
  have count : T.card = H.degree x := H.card_neighborFinset_eq_degree x
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have outside : d ≤ t.j * Tᶜ.card := by
    rw [card_compl, count]
    exact size.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (degree x) _))
  have edge : T.card * d ≤ t.j ^ 3 * cutSize H T := by
    have h := cut_from_walks H T t pos walks
    calc
      _ ≤ T.card * (t.j * Tᶜ.card) := Nat.mul_le_mul_left _ outside
      _ = T.card * Tᶜ.card * t.j := by ring
      _ ≤ cutSize H T * t.length * t.j * t.j := Nat.mul_le_mul_right _ h
      _ ≤ cutSize H T * t.j * t.j * t.j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t.short))
      _ = _ := by ring
  have jpos : 0 < t.j := lt_of_lt_of_le (by decide : 0 < 3) (t.long.trans t.short)
  have gap : T.card + (d - T.card) = d := Nat.add_sub_of_le (count.trans_le (degree x))
  have deficit : 5 * t.j ^ 3 * (d - T.card) ≤ d := by
    have mul := congrArg (fun z => 5 * t.j ^ 3 * z) gap
    rw [Nat.mul_add] at mul
    rw [← count] at high
    omega
  have half : d ≤ 2 * T.card := by
    have one : 1 ≤ t.j ^ 3 := Nat.one_le_of_lt (by positivity)
    have step := Nat.mul_le_mul_right (d - T.card) one
    nlinarith only [step, deficit, gap, Nat.zero_le T.card]
  have loss : 4 * t.j ^ 3 * (d - T.card + 1) ≤ d := by
    nlinarith only [deficit, large]
  have upper := missing_bound H T degree
  have bound : cutSize H T ≤ (missingPairs H T).card + T.card * (d - T.card + 1) := by
    have mul := congrArg (fun z => T.card * z) gap
    nlinarith only [mul, upper]
  change d ^ 2 ≤ 3 * t.j ^ 3 * (missingPairs H T).card
  nlinarith only [Nat.mul_le_mul_left (t.j ^ 3) bound, edge, Nat.mul_le_mul_left T.card loss,
    Nat.mul_le_mul_right d half, Nat.zero_le (d ^ 2)]

end TotalColoring.LargeCore
