import MultiFactors.Track

/-! An upper bound for changes of induced masses that allows
arbitrary new or deleted names. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

open Factor TotalColoring.Split

variable [DecidableEq E] (G)

theorem mass_upper {u : ℝ} (h : ∀ x, ((G.star A x).card:ℝ) ≤ u)
    (S : Finset V) : mass A (inSet G S) ≤ u*S.card := by
  have sub : Factor.part G A S ⊆ S.biUnion (G.star A) := by
    intro e he
    obtain ⟨hit,ha,_⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨G.a e,ha,G.mem_star.mpr ⟨hit,.inl rfl⟩⟩
  rw [mass_part]
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun x _ => h x)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem mass_plus (left : A \ B ⊆ D) (S : Finset V) :
    mass A (inSet G S) ≤ mass B (inSet G S) + mass D (inSet G S) := by
  simp only [mass_part,← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  obtain ⟨ha,hs⟩ := mem_filter.mp he
  by_cases hb : e ∈ B
  · exact mem_union_left _ (mem_filter.mpr ⟨hb,hs⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨left (mem_sdiff.mpr ⟨ha,hb⟩),hs⟩)

theorem mass_change (left : A \ B ⊆ D) (right : B \ A ⊆ D)
    {u : ℝ} (h : ∀ x, ((G.star D x).card:ℝ) ≤ u) (S : Finset V) :
    |mass B (inSet G S) - mass A (inSet G S)| ≤ u*S.card := by
  have old := mass_plus G left S
  have recent := mass_plus G right S
  have bound := mass_upper G h S
  exact abs_sub_le_iff.mpr ⟨by linarith only [recent,bound],by linarith only [old,bound]⟩

end
end MultiTotal.Entry
