import MultiFixedColor.Patterns

/-! Both assertions of the revised Lemma 2.8, including an empty family.
The nonroot bounds are data and are required to be nonnegative. -/

namespace MultiTotal.Linked.Data

open Finset
open scoped Classical

theorem lemma_2_8 {Q : Type} [Fintype Q] {j : ℕ} (D : Data Q j)
    (bounds : ∀ i ∉ D.roots, 0 ≤ D.d i) :
    (∑ x ∈ D.terms, D.weight x) ≤ ((j : ℝ) + 1) ^ (j + 1) *
      D.m 0 * (∏ i ∈ D.roots.erase 0, max 1 (D.m i)) *
        (∏ i ∈ univ \ D.roots, max 1 (D.d i)) ∧
    ∀ (L : Type) (C : Pos j → L), (∑ x ∈ D.pattern C, D.weight x) ≤
      (∏ i ∈ firsts C ∩ D.roots, D.m i) * ∏ i ∈ firsts C \ D.roots, D.d i :=
  ⟨D.linked_sum, fun _ C => D.linked_pattern_of_nonneg C bounds⟩

end MultiTotal.Linked.Data
