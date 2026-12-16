import MultiTotalNext.PadLabels

/-!
## Counting distinguished cores at one vertex

Use the unordered pair of opposite indices as the name of a core.
An ordinary core gives a singleton. This counts a bipartite core once,
even if both parts receive many incidences.
-/

namespace MultiTotal.PadClasses

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {G : Graph V E} (C : PadClasses G I)

def coreTag (i : I) := ({i, C.parts.opposite i} : Finset I)

omit [Fintype E] in
private theorem tag_eq {i j : I} (h : j ∈ C.coreTag i) : C.coreTag i = C.coreTag j := by
  rcases mem_insert.mp h with rfl | h
  · rfl
  · obtain rfl := mem_singleton.mp h
    rw [coreTag, coreTag, C.parts.inv i, pair_comm]

private def contacts (x : V) (S : Finset I) := S.biUnion (C.shore x)

private theorem contacts_tag (x : V) (i : I) :
    C.contacts x (C.coreTag i) = C.core x i := by
  ext e
  simp [contacts, coreTag, core]

variable [Fintype I]

def heavyCores (τ : ℝ) (d : ℕ) (x : V) := (C.heavy τ d x).image C.coreTag

theorem heavyCores_size {τ : ℝ} {d : ℕ} (hp : 0 < τ) (hd : 0 < d) {x : V}
    (bound : G.deg x ≤ d) : ((C.heavyCores τ d x).card : ℝ) ≤ 100 / τ := by
  let T := C.heavyCores τ d x
  have dis : (T : Set (Finset I)).PairwiseDisjoint (C.contacts x) := by
    intro S hS U hU ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hU
    refine disjoint_left.mpr fun e he hf => ?_
    obtain ⟨u, hu, a⟩ := mem_biUnion.mp he
    obtain ⟨v, hv, b⟩ := mem_biUnion.mp hf
    obtain rfl := C.shore_unique a b
    exact ne ((C.tag_eq hu).trans (C.tag_eq hv).symm)
  have sub : T.biUnion (C.contacts x) ⊆ G.star univ x := by
    intro e he
    obtain ⟨_, _, h⟩ := mem_biUnion.mp he
    obtain ⟨_, _, h'⟩ := mem_biUnion.mp h
    exact (mem_filter.mp h').1
  have est : (T.card : ℝ) * (τ * d / 100) ≤ (d : ℝ) := by
    calc
      _ = ∑ _S ∈ T, τ * d / 100 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ T, ((C.contacts x S).card : ℝ) := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
        rw [C.contacts_tag]
        exact (mem_filter.mp hi).2.2
      _ ≤ _ := by
        rw [← Nat.cast_sum, ← card_biUnion dis]
        exact Nat.cast_le.mpr ((card_le_card sub).trans bound)
  change (T.card : ℝ) ≤ _
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  linarith only [est]

theorem class_count {τ : ℝ} (hp : 0 < τ) (lab : V → E → Label τ) (x : V) :
    (((G.star univ x).image (lab x)).card : ℝ) ≤ 400 / τ + 4 :=
  (Nat.cast_le.mpr (card_le_univ _)).trans (label_size hp)

end
end MultiTotal.PadClasses
