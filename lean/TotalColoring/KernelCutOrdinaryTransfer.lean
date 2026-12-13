import TotalColoring.KernelCutOrdinary

/-! Section 7. Project onto the original vertices. In the graph of
kept edges the projection cannot enlarge the cut. Discarding ordinary
parts costs at most one degree per discarded vertex. Reinstating the
edges between opposite parts changes no cut across whole paired cores. -/

namespace TotalColoring.Host.Parts

open Finset Extraction
open scoped Classical
noncomputable section

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L β β' : ℝ} {d : ℕ} (R : P.Rows G L d)

def originalCutSet (U : Finset (P.Vertex G L d)) : Finset V :=
  U.toLeft.filter fun x => P.exterior x ∨ ∃ i, P.opposite i ≠ i ∧ x ∈ P.part i

theorem mem_originalCutSet (U : Finset (P.Vertex G L d)) (x : V) :
    x ∈ P.originalCutSet G U ↔ Sum.inl x ∈ U ∧
      (P.exterior x ∨ ∃ i, P.opposite i ≠ i ∧ x ∈ P.part i) := by
  rw [originalCutSet, mem_filter, mem_toLeft]

private theorem left_subset (U : Finset (P.Vertex G L d)) :
    U.toLeft.map (.inl : V ↪ P.Vertex G L d) ⊆ U := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact mem_toLeft.mp hy

variable [DecidableEq (P.Vertex G L d)]

theorem original_cut_core (U : Finset (P.Vertex G L d))
    (whole : ∀ i, P.opposite i ≠ i →
      P.originalCore G L d i ⊆ U ∨ Disjoint (P.originalCore G L d i) U)
    (i : I) (paired : P.opposite i ≠ i) :
    (P.part i ⊆ P.originalCutSet G U ∧ P.part (P.opposite i) ⊆ P.originalCutSet G U) ∨
    (Disjoint (P.part i) (P.originalCutSet G U) ∧
      Disjoint (P.part (P.opposite i)) (P.originalCutSet G U)) := by
  have first {x} (hx : x ∈ P.part i) : Sum.inl x ∈ P.originalCore G L d i :=
    mem_union_left _ (mem_map.mpr ⟨x, hx, rfl⟩)
  have second {x} (hx : x ∈ P.part (P.opposite i)) : Sum.inl x ∈ P.originalCore G L d i :=
    mem_union_right _ (mem_map.mpr ⟨x, hx, rfl⟩)
  rcases whole i paired with all | none
  · exact Or.inl ⟨fun x hx => (P.mem_originalCutSet G U x).mpr
      ⟨all (first hx), Or.inr ⟨i, paired, hx⟩⟩,
      fun x hx => (P.mem_originalCutSet G U x).mpr
        ⟨all (second hx), Or.inr ⟨_, P.inv.injective.ne paired, hx⟩⟩⟩
  · exact Or.inr ⟨disjoint_left.mpr fun x hx h =>
      disjoint_left.mp none (first hx) ((P.mem_originalCutSet G U x).mp h).1,
      disjoint_left.mpr fun x hx h =>
        disjoint_left.mp none (second hx) ((P.mem_originalCutSet G U x).mp h).1⟩

variable [Fintype V] [Fintype I]

omit [Fintype I] in
private theorem cut_reinsert (U : Finset (P.Vertex G L d))
    (whole : ∀ i, P.opposite i ≠ i →
      P.originalCore G L d i ⊆ U ∨ Disjoint (P.originalCore G L d i) U) :
    cut G (P.originalCutSet G U) ≤ cut (P.keep G) (P.originalCutSet G U) := by
  refine cut_embedding_le _ _ (.refl _) (by simp) ?_
  intro x hx y hy edge
  refine ⟨hy, ?_⟩
  rcases ((P.mem_originalCutSet G U x).mp hx).2 with ext | ⟨i, paired, hit⟩
  · exact (P.keep_outside G ext y).mpr edge
  rcases P.original_cut_core G U whole i paired with all | none
  · exact (P.keep_at G hit y).mpr ⟨edge, fun h => hy (all.2 h)⟩
  · exact (disjoint_left.mp none.1 hit hx).elim

omit [DecidableEq (P.Vertex G L d)] in
private theorem cut_original_kept (U : Finset (P.Vertex G L d)) :
    cut (P.keep G) U.toLeft ≤ cut (P.strip G L d (P.host G R)) U := by
  refine cut_embedding_le _ _ .inl (P.left_subset G U) ?_
  intro x _ y hy edge
  exact ⟨fun h => hy (mem_toLeft.mpr h), (P.strip_original G _ x y).mpr
    ((P.original_adj G R x y).mpr edge)⟩

omit [Fintype I] in
private theorem cost_discard (reg : G.IsRegularOfDegree d) {X Y : Finset V} (sub : X ⊆ Y) :
    cut (P.keep G) X ≤ cut (P.keep G) Y + (d : ℝ) * (Y \ X).card := by
  have step := cut_of_split_le (P.keep G) (disjoint_sdiff : Disjoint X (Y \ X))
  rw [union_sdiff_of_subset sub, cross_comm] at step
  refine step.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _x ∈ Y \ X, (d : ℝ) := by
      apply sum_le_sum
      intro x _
      rw [degreeTo, ← reg x, ← SimpleGraph.card_neighborFinset_eq_degree]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro y hy
      exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2.1
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private theorem count_discard (U : Finset (P.Vertex G L d)) :
    (U.toLeft \ P.originalCutSet G U).card ≤
      ((U ∩ P.liveZone G L d).filter fun x =>
        ¬ ∃ y : V, P.exterior y ∧ x = .inl y).card := by
  rw [← card_map (.inl : V ↪ P.Vertex G L d)]
  apply card_le_card
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  obtain ⟨inside, miss⟩ := mem_sdiff.mp hy
  have hit := mem_toLeft.mp inside
  have no := fun h => miss ((P.mem_originalCutSet G U y).mpr ⟨hit, h⟩)
  have live : Sum.inl y ∈ P.liveZone G L d := by
    rcases P.active_cases G L d (x := .inl y) id with h | ⟨i, paired, mem⟩
    · exact h
    obtain ⟨z, hz, eq⟩ := mem_map.mp mem
    have same : z = y := Sum.inl.inj eq
    exact (no (Or.inr ⟨i, paired, same ▸ hz⟩)).elim
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hit, live⟩, ?_⟩
  rintro ⟨z, ext, eq⟩
  have same : y = z := Sum.inl.inj eq
  exact no (Or.inl (same.symm ▸ ext))

private theorem count_live (U : Finset (P.Vertex G L d)) :
    (U ∩ P.liveZone G L d).card ≤ ((P.originalCutSet G U).filter P.exterior).card +
      ((U ∩ P.liveZone G L d).filter fun x =>
        ¬ ∃ y : V, P.exterior y ∧ x = .inl y).card := by
  let D := U ∩ P.liveZone G L d
  let p := fun x : P.Vertex G L d => ∃ y : V, P.exterior y ∧ x = .inl y
  have sub : D.filter p ⊆ ((P.originalCutSet G U).filter P.exterior).map
      (.inl : V ↪ P.Vertex G L d) := by
    intro x hx
    obtain ⟨inside, y, ext, rfl⟩ := mem_filter.mp hx
    exact mem_map.mpr ⟨y, mem_filter.mpr ⟨(P.mem_originalCutSet G U y).mpr
      ⟨(mem_inter.mp inside).1, Or.inl ext⟩, ext⟩, rfl⟩
  have le := card_le_card sub
  rw [card_map] at le
  exact (card_filter_add_card_filter_not (s := D) p).symm.le.trans
    (Nat.add_le_add_right le _)

theorem original_cut_transfer (reg : G.IsRegularOfDegree d) (realized : P.Realized G R β')
    (U : Finset (P.Vertex G L d)) (small : (U.card : ℝ) ≤ L * d)
    (few : cut (P.strip G L d (P.host G R)) U ≤ 6 * β * (d : ℝ) ^ 2)
    (whole : ∀ i, P.opposite i ≠ i →
      P.originalCore G L d i ⊆ U ∨ Disjoint (P.originalCore G L d i) U) :
    let X := P.originalCutSet G U
    cut G X ≤ 14 * β * (d : ℝ) ^ 2 ∧ (X.card : ℝ) ≤ U.card ∧
      ((U ∩ P.liveZone G L d).card : ℝ) ≤ (X.filter P.exterior).card + 8 * β * d := by
  have ordinary := P.cut_ordinary G R realized U small few
  have sub : P.originalCutSet G U ⊆ U.toLeft :=
    fun x hx => mem_toLeft.mpr ((P.mem_originalCutSet G U x).mp hx).1
  refine ⟨?_, ?_, ?_⟩
  · refine (P.cut_reinsert G U whole).trans ((P.cost_discard G reg sub).trans ?_)
    have discarded := (Nat.cast_le.mpr (P.count_discard G U)).trans ordinary
    have kept := (P.cut_original_kept G R U).trans few
    linarith only [kept, mul_le_mul_of_nonneg_left discarded (Nat.cast_nonneg (α := ℝ) d)]
  · have le := card_le_card (P.left_subset G U)
    rw [card_map] at le
    exact Nat.cast_le.mpr ((card_le_card sub).trans le)
  · have le := Nat.cast_le (α := ℝ) |>.mpr (P.count_live G U)
    rw [Nat.cast_add] at le
    exact le.trans (add_le_add le_rfl ordinary)

end
end TotalColoring.Host.Parts
