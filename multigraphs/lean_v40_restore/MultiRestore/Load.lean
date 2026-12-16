import MultiRestore.Pieces

/-! Local incidence of the new tests. A vertex belongs to at most
one part of each level, even for a request with very many sources. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

theorem family_load {I : Type} (T : Finset I) (f : I → Finset (Finset V))
    (scope : I → Finset V) {a b : ℕ} (x : V)
    (support : ∀ i ∈ T, ∀ B ∈ f i, x ∈ B → x ∈ scope i)
    (single : ∀ i ∈ T, ((f i).filter fun B => x ∈ B).card ≤ a)
    (load : (T.filter fun i => x ∈ scope i).card ≤ b) :
    ((T.biUnion f).filter fun B => x ∈ B).card ≤ b*a := by
  let L := T.filter fun i => x ∈ scope i
  let U := fun i => (f i).filter fun B => x ∈ B
  have sub : ((T.biUnion f).filter fun B => x ∈ B) ⊆ L.biUnion U := by
    intro B h
    obtain ⟨hit,hx⟩ := mem_filter.mp h
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hit
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,support _ hi _ hb hx⟩,mem_filter.mpr ⟨hb,hx⟩⟩
  apply (card_le_card sub).trans
  refine card_biUnion_le.trans ((sum_le_sum (fun i hi => single i (mem_filter.mp hi).1)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ load

theorem pieces_load (R : Finset V) (c : V → ℕ) {d : ℕ} (dp : 0 < d) (x : V) :
    ((pieces R c d).filter fun B => x ∈ B).card ≤ d := by
  refine le_trans (family_load (range d) (fun i => chunks (level R c i) d)
    (level R c) (a := 1) (b := d) x ?_ ?_ ?_) (Nat.mul_one d).le
  · intro i _ B hb hx
    exact chunks_sub _ dp _ hb hx
  · intro i _
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨a,xa⟩ := mem_filter.mp ha
    obtain ⟨b,xb⟩ := mem_filter.mp hb
    by_contra ne
    exact (disjoint_left.mp (chunks_disjoint _ dp a b ne)) xa xb
  · exact (card_filter_le _ _).trans (card_range _).le

end
end MultiTotal.Restore
