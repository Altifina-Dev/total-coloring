import MultiPlacement.Plan
import MultiSide.Bridge
import MultiSide.Tests

/-! The two sets of representatives form a single balance test.
The center stays outside their union. The tests can be paired
together with all parts kept in the original host. -/

namespace MultiTotal.Placement

open Finset Graph Attach TotalColoring.Host
open Side (Paired Checks coverage_bound lift_bounds expand_offset)
open scoped Classical
noncomputable section

variable {V E I L : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {C F : I → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    {loc : V → Option (Σ i, C i)} {sep : Separate G loc}
    {H : ∀ i, Graph (C i) (F i)} [Fintype L] [DecidableEq L]
    {p : ℕ} {θ b : ℝ} {S U W : I → Finset V} {s : I → ℤ} {paired : I → Prop}

omit [Fintype I] [Fintype L] in
theorem Placed.plain_count (h : Placed G S U W paired s p θ b loc H)
    (M : (assemble G loc sep H).Painting L) (i : I) (plain : ¬paired i) (l : L) :
    ((expand M).coverage (S i) l:ℝ) ≤ b := by
  have eq (x) : target loc x ∈ block V C i ↔ x ∈ S i := by
    rw [← h.parts i]
    simp only [part,mem_filter,mem_univ,true_and]
  have le := coverage_bound M (S i) (block V C i) eq l
  rw [block,card_map,card_univ] at le
  exact (Nat.cast_le.mpr le).trans (h.plain i plain)

theorem Placed.tests (h : Placed G S U W paired s p θ b loc H)
    (sep : Separate G loc) (card : Fintype.card L = p) :
    ∃ T : I → Finset (V ⊕ Σ i, C i), (∀ i, T i ⊆ block V C i) ∧
      ∀ D : PairedParts (V ⊕ Σ i, C i), (∀ i, T i ∈ D.parts) →
      ∀ M : (assemble G loc sep H).Painting L, D.Balanced M →
        Checks (expand M) S U W paired s p θ b := by
  have test (i : I) : ∃ T ⊆ block V C i, paired i →
      ∃ (A B : Finset (C i)) (z : C i),
        Paired (H i) p p (load G loc i) θ (s i) A B z ∧
        (∀ x, target loc x ∈ A.map (node V C i) ↔ x ∈ U i) ∧
        (∀ x, target loc x ∈ B.map (node V C i) ↔ x ∈ W i) ∧
        (A.card:ℝ) ≤ b ∧ (B.card:ℝ) ≤ b ∧
        T = A.map (node V C i) ∪ B.map (node V C i) := by
    by_cases q : paired i
    · obtain ⟨A,B,z,localData,left,right,ca,cb⟩ := h.both i q
      refine ⟨_,?_,fun _ => ⟨A,B,z,localData,left,right,ca,cb,rfl⟩⟩
      exact union_subset (map_subset_map.mpr (subset_univ _))
        (map_subset_map.mpr (subset_univ _))
    exact ⟨∅,empty_subset _,fun a => (q a).elim⟩
  choose T ok using test
  refine ⟨T,fun i => (ok i).1,?_⟩
  intro D incl M bal
  refine ⟨h.plain_count M,?_⟩
  intro i pair
  obtain ⟨A,B,z,localData,left,right,ca,cb,eq⟩ := (ok i).2 pair
  refine ⟨fun l => ⟨?_,?_⟩,?_⟩
  · have le := coverage_bound M _ _ left l
    rw [card_map] at le
    exact (Nat.cast_le.mpr le).trans ca
  · have le := coverage_bound M _ _ right l
    rw [card_map] at le
    exact (Nat.cast_le.mpr le).trans cb
  · have mem := incl i
    rw [eq] at mem
    obtain ⟨τ,bound⟩ := lift_bounds G loc sep H i localData M card bal mem
    have diff : ((A.map (node V C i)).card:ℤ) - (B.map (node V C i)).card = s i := by
      rw [card_map,card_map]
      exact localData.diff
    rw [expand_offset M _ _ _ _ left right diff]
    exact ⟨_,τ,bound⟩

theorem Placed.common {J : Type} [Fintype J] (h : Placed G S U W paired s p θ b loc H)
    (sep : Separate G loc) (card : Fintype.card L = p)
    (P : Parts J V) (nonempty : ∀ i, (P.part i).Nonempty)
    (kept : J → Prop) (compat : ∀ i, kept i → kept (P.opposite i)) :
    ∃ D : PairedParts (V ⊕ Σ i, C i),
      (∀ i, kept i → (P.part i).map Function.Embedding.inl ∈ D.parts ∧
        D.mate ((P.part i).map Function.Embedding.inl) =
          (P.part (P.opposite i)).map Function.Embedding.inl) ∧
      (∀ x, P.exterior x → ∀ R ∈ D.blocks, Sum.inl x ∉ R) ∧
      ∀ M : (assemble G loc sep H).Painting L, D.Balanced M →
        Checks (expand M) S U W paired s p θ b := by
  obtain ⟨T,sub,good⟩ := h.tests sep card
  obtain ⟨D,use,old,out⟩ := Side.tests P nonempty kept compat C T sub
  exact ⟨D,old,out,good D use⟩

end
end MultiTotal.Placement
