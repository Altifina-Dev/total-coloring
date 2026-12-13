import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log

/-! Section 6. Take the initial and final segments of the palette
of the largest power-of-two size available. Their union is the full
palette, including when that size already equals the palette size. -/

namespace TotalColoring.Spread

theorem cover (C : Type) [Fintype C] {r : ℕ} (pos : 1 ≤ r) (card : Fintype.card C = r) :
    ∃ (k : ℕ) (e f : Fin (2 ^ k) ↪ C), r < 2 * 2 ^ k ∧
      ∀ c, c ∈ Set.range e ∨ c ∈ Set.range f := by
  let k := Nat.log 2 r
  have le : 2 ^ k ≤ r := Nat.pow_log_le_self 2 (by omega)
  have lt : r < 2 * 2 ^ k := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  let a := (Fintype.equivFinOfCardEq card).symm
  let left := Fin.castLEEmb le
  let right := left.trans Fin.revPerm.toEmbedding
  refine ⟨k, left.trans a.toEmbedding, right.trans a.toEmbedding, lt, ?_⟩
  intro c
  obtain ⟨x, rfl⟩ := a.surjective c
  by_cases h : x.val < 2 ^ k
  · exact .inl ⟨⟨x.val, h⟩, rfl⟩
  · have hr : x.rev.val < 2 ^ k := by
      rw [Fin.val_rev]
      omega
    exact .inr ⟨⟨x.rev.val, hr⟩, congrArg a (Fin.rev_rev x)⟩

end TotalColoring.Spread
