import TotalColoring.SlotsLarge

/-!
# Vertex coloring from disjoint nonadjacent pairs

Give each pair a different color. In any neighborhood containing both
ends of a pair we may ignore one end when counting forbidden colors.
This saving persists during all subsequent greedy steps. Keeping a cap
on each color class then costs at most the number of already full classes.
-/

namespace TotalColoring

open SimpleGraph Finset Conformability
open scoped Classical

/-- An indexed family of disjoint independent pairs. -/
structure IndependentPairs {V : Type*} (H : SimpleGraph V) where
  t : ℕ
  ends : Fin t × Bool ↪ V
  nonedge : ∀ i, ¬H.Adj (ends (i, false)) (ends (i, true))

namespace IndependentPairs

variable {V : Type*} {H : SimpleGraph V} (M : IndependentPairs H)

noncomputable def paired := univ.image M.ends

def common [DecidableRel H.Adj] (x : V) : Finset (Fin M.t) :=
  univ.filter fun i => H.Adj x (M.ends (i, false)) ∧ H.Adj x (M.ends (i, true))

theorem mem_paired (i : Fin M.t) (b : Bool) : M.ends (i, b) ∈ M.paired :=
  mem_image.mpr ⟨(i, b), mem_univ _, rfl⟩

/-- Delete one end of each monochromatic pair entirely in the neighborhood.
The image of the neighborhood under the coloring does not change. -/
theorem saving [Fintype V] [DecidableRel H.Adj] {q : ℕ} (f : V → Fin q)
    (same : ∀ i, f (M.ends (i, false)) = f (M.ends (i, true))) (x : V) :
    ((H.neighborFinset x).image f).card + (M.common x).card ≤ H.degree x := by
  let D := (M.common x).image fun i => M.ends (i, false)
  have size : D.card = (M.common x).card := card_image_of_injective _ fun _ _ h =>
    congrArg Prod.fst (M.ends.injective h)
  have sub : D ⊆ H.neighborFinset x := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2.1
  have keep : (H.neighborFinset x).image f ⊆ ((H.neighborFinset x) \ D).image f := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    by_cases h : y ∈ D
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨M.ends (i, true), mem_sdiff.mpr ⟨?_, ?_⟩, (same i).symm⟩
      · exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2.2
      · intro bad
        obtain ⟨j, _, eq⟩ := mem_image.mp bad
        exact Bool.false_ne_true (congrArg Prod.snd (M.ends.injective eq))
    · exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hy, h⟩, rfl⟩
  have h := (card_le_card keep).trans card_image_le
  rw [← size, ← H.card_neighborFinset_eq_degree]
  exact (Nat.add_le_add_right h _).trans_eq (card_sdiff_add_card_eq_card sub)

variable {q : ℕ}

private theorem first_colors (ban : V → Finset (Fin q)) (r : ℕ)
    (few : ∀ x, (ban x).card ≤ r) (space : 2 * r + M.t < q) :
    ∃ f : V → Fin q, (∀ x ∈ M.paired, f x ∉ ban x) ∧
      (∀ x ∈ M.paired, ∀ y ∈ M.paired, H.Adj x y → f x ≠ f y) ∧
      (∀ i, f (M.ends (i, false)) = f (M.ends (i, true))) ∧
      ∀ c, (M.paired.filter fun x => f x = c).card ≤ 2 := by
  have pos : 0 < q := by omega
  let row (i : Fin M.t) := (ban (M.ends (i, false)) ∪ ban (M.ends (i, true)))ᶜ
  have omitRow (i) : Fintype.card (Fin q) - (row i).card ≤ 2 * r := by
    unfold row
    rw [card_compl]
    have := (card_union_le _ _).trans (Nat.add_le_add (few (M.ends (i, false)))
      (few (M.ends (i, true))))
    omega
  obtain ⟨g, allowed⟩ := hall_of_bounded_omissions row (2 * r) M.t
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega) omitRow
    (fun c => (card_le_univ _).trans_eq (Fintype.card_fin _)) (by simpa using space)
  let f := Function.extend M.ends (fun p => g p.1) (fun _ => (⟨0, pos⟩ : Fin q))
  have eq (i : Fin M.t) (b : Bool) : f (M.ends (i, b)) = g i :=
    M.ends.injective.extend_apply _ _ _
  refine ⟨f, ?_, ?_, fun i => (eq i false).trans (eq i true).symm, ?_⟩
  · intro x hx
    obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hx
    rw [eq]
    have good := mem_compl.mp (allowed i)
    cases b
    · exact fun h => good (mem_union_left _ h)
    · exact fun h => good (mem_union_right _ h)
  · intro x hx y hy adj same
    obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j, e⟩, _, rfl⟩ := mem_image.mp hy
    rw [eq, eq] at same
    obtain rfl := g.injective same
    cases b <;> cases e
    · exact adj.ne rfl
    · exact M.nonedge i adj
    · exact M.nonedge i adj.symm
    · exact adj.ne rfl
  · intro c
    by_cases hc : ∃ i, g i = c
    · obtain ⟨i, rfl⟩ := hc
      have sub : (M.paired.filter fun x => f x = g i) ⊆ {M.ends (i, false), M.ends (i, true)} := by
        intro x hx
        obtain ⟨mem, color⟩ := mem_filter.mp hx
        obtain ⟨⟨j, b⟩, _, rfl⟩ := mem_image.mp mem
        rw [eq] at color
        obtain rfl := g.injective color
        cases b <;> simp
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    · have h : (M.paired.filter fun x => f x = c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨mem, color⟩ := mem_filter.mp hx
        obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp mem
        exact hc ⟨i, (eq i b).symm.trans color⟩
      simp [h]

/-- Initial pairs have distinct names. For the greedy completion each
neighborhood needs k choices beyond its external bans and the number of
distinct neighbor colors. A cap of v suffices when k times v covers the
order. No condition on the order of the ambient graph is used. -/
theorem vertex_assignment [Fintype V] [DecidableRel H.Adj]
    (ban : V → Finset (Fin q)) (r k v : ℕ)
    (few : ∀ x, (ban x).card ≤ r) (space : 2 * r + M.t < q)
    (slack : ∀ x ∉ M.paired, H.degree x + r + k ≤ q + (M.common x).card)
    (two : 2 ≤ v) (budget : Fintype.card V ≤ k * v) :
    ∃ f : H.Coloring (Fin q), (∀ x, f x ∉ ban x) ∧
      (∀ i, f (M.ends (i, false)) = f (M.ends (i, true))) ∧
      ∀ c, (univ.filter fun x => f x = c).card ≤ v := by
  have build (T : Finset V) : ∃ f : V → Fin q,
      (∀ x ∈ T ∪ M.paired, f x ∉ ban x) ∧
      (∀ x ∈ T ∪ M.paired, ∀ y ∈ T ∪ M.paired, H.Adj x y → f x ≠ f y) ∧
      (∀ i, f (M.ends (i, false)) = f (M.ends (i, true))) ∧
      ∀ c, ((T ∪ M.paired).filter fun x => f x = c).card ≤ v := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨f, good, valid, same, cap⟩ := M.first_colors ban r few space
      rw [empty_union]
      exact ⟨f, good, valid, same, fun c => (cap c).trans two⟩
    | @insert x T hx ih =>
      rw [insert_union]
      by_cases paired : x ∈ M.paired
      · rw [insert_eq_of_mem (mem_union_right _ paired)]
        exact ih
      let S := T ∪ M.paired
      have new : x ∉ S := fun h => (mem_union.mp h).elim hx paired
      obtain ⟨f, good, valid, same, cap⟩ := ih
      let count (c) := (S.filter fun y => f y = c).card
      let full := univ.filter fun c => v ≤ count c
      have spent : full.card * v ≤ S.card := by
        have total : ∑ c, count c = S.card := by
          simpa [count] using sum_card_fiberwise_eq_card_filter S univ f
        calc
          _ = ∑ _c ∈ full, v := by simp
          _ ≤ ∑ c ∈ full, count c := sum_le_sum fun c hc => (mem_filter.mp hc).2
          _ ≤ ∑ c, count c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by omega)
          _ = _ := total
      have small : full.card < k := by
        have h := card_le_univ (insert x S)
        rw [card_insert_of_notMem new] at h
        by_contra! h'
        have := Nat.mul_le_mul_right v h'
        omega
      let used := (H.neighborFinset x).image f
      have usedBound : used.card + (M.common x).card ≤ H.degree x := M.saving f same x
      have bad : (ban x ∪ used ∪ full).card < (univ : Finset (Fin q)).card := by
        rw [card_univ, Fintype.card_fin]
        have := card_union_le (ban x ∪ used) full
        have := card_union_le (ban x) used
        have := few x
        have := slack x paired
        omega
      obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card bad
      have allowed := not_or.mp (mt mem_union.mpr hc)
      have goodColor := not_or.mp (mt mem_union.mpr allowed.1)
      have spare : count c < v := by simpa [full] using allowed.2
      have avoids (y) (adj : H.Adj x y) : c ≠ f y := fun eq =>
        goodColor.2 (eq ▸ mem_image_of_mem f ((H.mem_neighborFinset _ _).mpr adj))
      let g := Function.update f x c
      have old {y} (h : y ∈ S) : g y = f y :=
        Function.update_of_ne (show y ≠ x from fun eq => new (eq ▸ h)) ..
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | past
        · simpa [g] using goodColor.1
        · rw [old past]
          exact good _ past
      · intro y hy z hz adj
        by_cases ey : y = x
        · subst y
          simpa [g, Function.update_of_ne adj.ne.symm] using avoids _ adj
        have prev := (mem_insert.mp hy).resolve_left ey
        by_cases ez : z = x
        · subst z
          simpa [g, Function.update_of_ne adj.ne] using (avoids _ adj.symm).symm
        have last := (mem_insert.mp hz).resolve_left ez
        rw [old prev, old last]
        exact valid y prev z last adj
      · intro i
        rw [old (mem_union_right T (M.mem_paired i false)), old (mem_union_right T (M.mem_paired i true))]
        exact same i
      · intro j
        have sameOn : (S.filter fun y => g y = j) = S.filter fun y => f y = j :=
          filter_congr fun y hy => by rw [old hy]
        change ((insert x S).filter fun y => g y = j).card ≤ v
        rw [filter_insert, sameOn]
        by_cases eq : c = j
        · subst j
          have out : x ∉ S.filter (fun y => f y = c) := fun h => new (mem_filter.mp h).1
          simpa [g, out, count] using spare
        · simpa [g, S, eq] using cap j
  obtain ⟨f, good, valid, same, cap⟩ := build univ
  have full : (univ : Finset V) ∪ M.paired = univ :=
    eq_univ_of_forall (fun x => mem_union_left _ (mem_univ x))
  rw [full] at good valid cap
  let col := SimpleGraph.Coloring.mk (G := H) f (fun {x y} h => valid x (mem_univ _) y (mem_univ _) h)
  exact ⟨col, fun x => good x (mem_univ _), same, cap⟩

end IndependentPairs
end TotalColoring
