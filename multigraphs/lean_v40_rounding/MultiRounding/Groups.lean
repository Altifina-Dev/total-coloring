import MultiRounding.PoolLaw

/-! A regular test or any part of a group has a bounded expected
number of misses in each factor. Auxiliary copies from other groups
avoid both parts of a tested bipartite core. -/

namespace MultiTotal.Rounding

open Finset Distribution
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)

theorem group_budget [Fintype C] (base : ∀ c, (P c).Base)
    {d : ℕ} (count : Fintype.card C ≤ d) (S : Finset V)
    (test : ∀ c, (S ⊆ (P c).M ∧ S.card ≤ 1001 * (P c).n) ∨ ∃ i, S ⊆ (P c).B i) :
    goal (fun c => (q c).m) S ≤ 1001 * d := by
  have one (c) : (∑ x ∈ S, (q c).m x) ≤ 1001 := by
    rcases test c with ⟨sub, small⟩ | ⟨i,sub⟩
    · rw [Layer.regular_miss (P := P c) (q c).assigned sub]
      have pos : (0:ℝ) < (P c).n := Nat.cast_pos.mpr (base c).np
      rw [div_le_iff₀ pos]
      exact_mod_cast small
    · apply (sum_le_sum_of_subset_of_nonneg sub
        (fun x hx _ => ((q c).assigned.bounds i x hx).1)).trans
      rw [Layer.B,(q c).assigned.mass]
      exact ((base c).cap i).trans (by norm_num)
  calc
    _ ≤ ∑ _c : C, (1001:ℝ) := sum_le_sum fun c _ => one c
    _ = 1001 * (Fintype.card C:ℝ) := by rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) (by norm_num)

variable [Fintype (Pooled G P q)]

def auxiliaryNames : Finset (Pooled G P q) := univ.filter fun e => e.isRight = true

theorem pool_opposite (base : ∀ c, (P c).Base) (L R : Finset V)
    (pair : ∀ c, ∃ i, (P c).L i = L ∧ (P c).R i = R) (ne : R.Nonempty) :
    ∀ e ∈ auxiliaryNames G P q, ((pool G P q).a e ∈ L ∧ (pool G P q).b e ∈ R) ∨
      ((pool G P q).a e ∈ R ∧ (pool G P q).b e ∈ L) ∨
      ((pool G P q).a e ∉ L ∪ R ∧ (pool G P q).b e ∉ L ∪ R) := by
  rintro (e | ⟨c,r⟩) he
  · simp [auxiliaryNames] at he
  obtain ⟨i, hl, hr⟩ := pair c
  obtain ⟨j, hx, hy, opp⟩ := pool_auxiliary G P q c r
  change (r.val.1 ∈ L ∧ r.val.2 ∈ R) ∨ (r.val.1 ∈ R ∧ r.val.2 ∈ L) ∨
    (r.val.1 ∉ L ∪ R ∧ r.val.2 ∉ L ∪ R)
  rw [← hl,← hr]
  by_cases eq : i = j
  · subst j
    rcases opp (hr.symm ▸ ne) with h | h
    · exact Or.inl h
    exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨fun h => eq ((base c).groups.unique i j _ h hx),
    fun h => eq ((base c).groups.unique i j _ h hy)⟩)

end
end MultiTotal.Rounding
