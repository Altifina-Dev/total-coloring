import TotalColoring.RestoreLayout
import TotalColoring.RestoreClone

/-! Section 5. All tests are taken in individual copies. A vertex
belongs only to the tests in its own copy, so the incidence bound
does not depend on the number of copies. -/

namespace TotalColoring.Restore

open Finset Round

variable {V K C : Type} {S T : Finset V} {A : Finset (Finset V)}
    {Y Z U : K → Finset V} {X : V → Finset V} {d p N : ℕ}

@[simp] theorem layer_singleton (i : C) (x : V) : layer i {x} = {(i, x)} := by
  rw [layer, map_singleton]
  rfl

theorem layer_subset (i : C) (h : S ⊆ T) : layer i S ⊆ layer i T := by
  intro x hx
  obtain ⟨eq, mem⟩ := (mem_layer _ _ _).mp hx
  exact (mem_layer _ _ _).mpr ⟨eq, h mem⟩

theorem layer_disjoint (i j : C) (h : Disjoint S T) : Disjoint (layer i S) (layer j T) :=
  disjoint_left.mpr fun _ a b => disjoint_left.mp h ((mem_layer _ _ _).mp a).2
    ((mem_layer _ _ _).mp b).2

theorem parts_disjoint (C : Type) (h : Pairwise fun i j => Disjoint (U i) (U j)) :
    Pairwise fun i j => Disjoint (parts C U i) (parts C U j) := by
  intro i j ne
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hi, a⟩ := (mem_layer _ _ _).mp hx
  obtain ⟨hj, b⟩ := (mem_layer _ _ _).mp hy
  exact disjoint_left.mp (h (fun eq => ne (Prod.ext (hi.trans hj.symm) eq))) a b

theorem Sides.copies (h : Sides Y Z) (C : Type) : Sides (parts C Y) (parts C Z) :=
  ⟨parts_disjoint C h.left, parts_disjoint C h.right,
    fun i j => layer_disjoint i.1 j.1 (h.sep i.2 j.2)⟩

theorem level_layer (i : C) (S : Finset V) (X : V → Finset V) (j : ℕ) :
    level (layer i S) (parts C X) j = layer i (level S X j) := by
  ext x
  simp [level, parts, and_assoc]

section Family

variable [DecidableEq V] [Fintype C] [DecidableEq C]

theorem mem_layers {B : Finset (C × V)} :
    B ∈ layers C A ↔ ∃ (i : C) (S : Finset V), S ∈ A ∧ layer i S = B := by
  simp [layers]

theorem layer_mem_layers (i : C) (h : S ∈ A) : layer i S ∈ layers C A :=
  mem_layers.mpr ⟨i, S, h, rfl⟩

theorem layer_test (i : C) (h : S ∈ A ∨ S = ∅) :
    layer i S ∈ layers C A ∨ layer i S = ∅ := by
  rcases h with mem | rfl
  · exact .inl (layer_mem_layers i mem)
  · exact .inr (by simp [layer])

theorem layers_few (i : C) (x : V) :
    ((layers C A).filter fun S => (i, x) ∈ S).card ≤ (A.filter fun S => x ∈ S).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := layer i))
  intro B hB
  obtain ⟨mem, hx⟩ := mem_filter.mp hB
  obtain ⟨j, S, hs, rfl⟩ := mem_layers.mp mem
  obtain ⟨eq, inS⟩ : j = i ∧ x ∈ S := (mem_layer _ _ _).mp hx
  subst j
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hs, inS⟩)

theorem layers_family (h : Family A d p N) (C : Type) [Fintype C] [DecidableEq C] :
    Family (layers C A) d p N := by
  constructor
  · rintro ⟨i, x⟩
    exact (layers_few i x).trans (h.few x)
  · rintro ⟨i, x⟩
    rw [← layer_singleton]
    exact layer_mem_layers i (h.singles x)
  · intro B hb
    obtain ⟨i, S, hs, rfl⟩ := mem_layers.mp hb
    rw [card_layer]
    exact h.size S hs
  · intro B hb
    obtain ⟨i, S, hs, rfl⟩ := mem_layers.mp hb
    rw [card_layer]
    exact h.small S hs

end Family

theorem Layout.copies [Fintype V] [DecidableEq V] {D : SimpleGraph V} [DecidableRel D.Adj]
    {γ : ℝ} (h : Layout D A Y Z U X d p N γ) (C : Type) [Fintype C] [DecidableEq C] :
    Layout (clone C D) (layers C A) (parts C Y) (parts C Z) (parts C U) (parts C X) d p N γ := by
  refine ⟨?_, ?_, layers_family h.fam C, h.sides.copies C,
    fun k => layer_mem_layers k.1 (h.left k.2), fun k => layer_mem_layers k.1 (h.right k.2),
    ?_, ?_, parts_disjoint C h.sep, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩
    rw [clone_degree]
    exact h.low x
  · rintro ⟨i, x⟩
    rw [clone_neighbors]
    exact layer_mem_layers i (h.orig x)
  · intro k
    rw [parts, card_layer]
    exact h.large k.2
  · rintro ⟨i, k⟩ ⟨j, z⟩ hz
    obtain ⟨eq, mem⟩ : i = j ∧ z ∈ Z k := (mem_layer _ _ _).mp hz
    subst j
    rw [clone_neighbors]
    exact layer_subset i (h.pure k z mem)
  · intro k
    rw [parts, card_layer]
    exact h.size k.2
  · rintro ⟨i, x⟩
    rw [clone_neighbors]
    exact layer_subset i (h.sub x)
  · rintro ⟨i, k⟩ ⟨j, x⟩ hx
    obtain ⟨eq, mem⟩ : i = j ∧ x ∈ U k := (mem_layer _ _ _).mp hx
    subst j
    exact layer_test i (h.rows k x mem)
  · intro k j hj
    rw [parts, level_layer]
    exact layer_test k.1 (h.levels k.2 j hj)
  · rintro ⟨i, k⟩ ⟨j, x⟩ hx ⟨l, y⟩ e off
    have eq : i = j := (mem_union.mp hx).elim (fun a => ((mem_layer _ _ _).mp a).1)
      (fun a => ((mem_layer _ _ _).mp a).1)
    have eq' : j = l := e.1
    subst l
    subst j
    simp only [parts, mem_union, mem_layer, across, true_and] at hx off ⊢
    exact h.cover k x (mem_union.mpr hx) y e.2 off

end TotalColoring.Restore
