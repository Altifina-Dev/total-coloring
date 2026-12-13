import TotalColoring.SplitSupport

/-! Bound the part of an internal edge count left after taking the
short even sets. The two orientations of a vertex and its incidence
labels give at most twice the number of labels in copies. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype I] {m n : ℕ}

theorem residual (l r : V × V → Bool × V × I) (apart : ∀ e f, l e ≠ r f)
    (ends : ∀ e, (l e).2.1 = e.1 ∧ (r e).2.1 = e.2)
    (A : Finset (V × V)) (short : Sparse (incidence l r) A m)
    (len : 4 * n ≤ m) (S : Finset V) (size : 2 * Fintype.card I * S.card < 2 ^ n) :
    mass A (within S) / 2 ≤ 2 * (Fintype.card I : ℝ) * S.card := by
  let T := (univ : Finset Bool) ×ˢ (S ×ˢ (univ : Finset I))
  have card : T.card = 2 * Fintype.card I * S.card := by
    simp only [T, card_product, card_univ, Fintype.card_bool]
    ring
  have sparse : Sparse (incidence l r) (internal A S) m :=
    fun U sub => short U (sub.trans (filter_subset _ _))
  have inside (e) (he : e ∈ internal A S) (x) (hx : incidence l r x e) : x ∈ T := by
    obtain ⟨_, a, b⟩ := mem_filter.mp he
    rcases hx with rfl | rfl
    · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨(ends e).1.symm ▸ a, mem_univ _⟩⟩
    · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨(ends e).2.symm ▸ b, mem_univ _⟩⟩
  have le := sparse.density (fun e _ => ⟨_, _, incidence_ends l r apart e⟩)
    inside len (card.trans_lt size)
  rw [card] at le
  rw [mass_internal, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ)]
  exact_mod_cast le

variable {A U : Finset (V × V)}

theorem dev_sum (sub : U ⊆ A) (S : Finset V) :
    deviation A U (within S) =
      ∑ e ∈ internal A S, ((if e ∈ U then (1 : ℝ) else 0) - 1 / 2) := by
  have eq : (internal A S).filter (fun e => e ∈ U) = internal U S := by
    ext e
    simp only [internal, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  rw [deviation, mass_internal, mass_internal, sum_sub_distrib, ← sum_filter, eq,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem dev_all (G : SimpleGraph V) (h : Orients G A) (sub : U ⊆ A) {N : ℕ} {a : ℝ}
    (bound : ∀ S : Finset V, S.Nonempty → S.card ≤ N → (G.induce (S : Set V)).Connected →
      |deviation A U (within S)| ≤ a * S.card)
    (S : Finset V) (size : S.card ≤ N) : |deviation A U (within S)| ≤ a * S.card := by
  simp_rw [dev_sum sub] at bound ⊢
  exact aggregate G A (fun e he => (h.edges _ _).mpr (.inl he)) _ bound S size

end
end TotalColoring.Split
