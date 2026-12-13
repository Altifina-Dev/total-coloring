import TotalColoring.HostUnion

/-!
# Deleting both matchings

A matching is a spanning subgraph of degree zero on its missed vertices
and degree one elsewhere. For the second matching the two ends of an
edge are a missed vertex and its distinct Hall representative.
-/

namespace TotalColoring.EvenHost

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} {X W : Finset V} {G M : SimpleGraph V}

structure Representatives (G : SimpleGraph V) (X W : Finset V) (f : ↥X ↪ V) : Prop where
  used : ∀ i, f i ∈ W \ X
  edge : ∀ i, G.Adj i.val (f i)

def targets (f : ↥X ↪ V) : Finset V := univ.map f

variable {f : ↥X ↪ V} (h : Representatives G X W f)

namespace Representatives

theorem mem_targets (i : X) : f i ∈ targets f :=
  mem_map.mpr ⟨i, mem_univ _, rfl⟩

include h

theorem subset : targets f ⊆ W \ X := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_map.mp hv
  exact h.used i

theorem separate : Disjoint X (targets f) :=
  Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (h.subset hy)).2 hx

def second : SimpleGraph V where
  Adj x y := ∃ i : X, (x = i.val ∧ y = f i) ∨ (x = f i ∧ y = i.val)
  symm.symm x y := by
    rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  loopless.irrefl x := by
    rintro ⟨i, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact (h.edge i).ne (hx.symm.trans hy)
    · exact (h.edge i).ne (hy.symm.trans hx)

theorem subgraph : h.second ≤ G := by
  rintro _ _ ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h.edge i
  · exact (h.edge i).symm

variable [Fintype V]

theorem second_degree (x : V) :
    h.second.degree x = if x ∈ X ∪ targets f then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree]
  split
  next hx =>
    rcases mem_union.mp hx with left | right
    · let i : X := ⟨x, left⟩
      have eq : h.second.neighborFinset x = {f i} := by
        ext y
        rw [mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨j, ⟨hx, rfl⟩ | ⟨hx, _⟩⟩
          · exact congrArg f (Subtype.ext hx.symm)
          · exact ((mem_sdiff.mp (h.used j)).2 (hx ▸ left)).elim
        · rintro rfl
          exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      rw [eq, card_singleton]
    · obtain ⟨i, _, rfl⟩ := mem_map.mp right
      have eq : h.second.neighborFinset (f i) = {i.val} := by
        ext y
        rw [mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨j, ⟨hx, _⟩ | ⟨hx, rfl⟩⟩
          · exact ((mem_sdiff.mp (h.used i)).2 (hx.symm ▸ j.property)).elim
          · exact congrArg Subtype.val (f.injective hx.symm)
        · rintro rfl
          exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      rw [eq, card_singleton]
  next hx =>
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := hy
    · exact hx (mem_union_left _ i.property)
    · exact hx (mem_union_right _ (mem_targets i))

variable [DecidableRel M.Adj] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem disjoint (first : ∀ x, M.degree x = if x ∈ X then 0 else 1) :
    Disjoint M h.second := by
  have none (i : X) (v : V) (adj : M.Adj i.val v) : False := by
    have pos := card_pos.mpr (show (M.neighborFinset i.val).Nonempty from
      ⟨v, (mem_neighborFinset _ _ _).mpr adj⟩)
    rw [card_neighborFinset_eq_degree, first] at pos
    simp [i.property] at pos
  apply SimpleGraph.disjoint_left.mpr
  rintro x y adj ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact none i _ adj
  · exact none i _ adj.symm

abbrev residual (M : SimpleGraph V) := G \ (M ⊔ h.second)

theorem residual_degree {d : ℕ} (reg : G.IsRegularOfDegree d) (sub : M ≤ G)
    (first : ∀ x, M.degree x = if x ∈ X then 0 else 1) (x : V) :
    (h.residual M).degree x + (if x ∈ targets f then 2 else 1) = d := by
  have le : M ⊔ h.second ≤ G := sup_le sub h.subgraph
  have sep : Disjoint (h.residual M) (M ⊔ h.second) :=
    SimpleGraph.disjoint_left.mpr fun _ _ adj del => adj.2 del
  have eq : h.residual M ⊔ (M ⊔ h.second) = G := by
    rw [residual, sdiff_sup_self, sup_of_le_left le]
  have counts := Host.sup_degree _ _ sep x
  have same : (h.residual M ⊔ (M ⊔ h.second)).neighborFinset x = G.neighborFinset x := by
    ext y
    rw [mem_neighborFinset, mem_neighborFinset, eq]
  rw [← card_neighborFinset_eq_degree, same, card_neighborFinset_eq_degree, reg x,
    Host.sup_degree M h.second (h.disjoint first), first, h.second_degree] at counts
  by_cases hx : x ∈ X
  · have no := Finset.disjoint_left.mp h.separate hx
    simpa [hx, no] using counts.symm
  · by_cases used : x ∈ targets f <;> simp [hx, used] at counts ⊢ <;> omega

end Representatives

end

end TotalColoring.EvenHost
