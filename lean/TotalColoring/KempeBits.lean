import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod

/-! Address a palette of size 2^n by Boolean strings. At step i
the pairs agree outside bit i, so both colors have the same old
address. The next address records that bit as well. -/

namespace TotalColoring.Kempe

theorem exists_bits {C : Type} [Fintype C] {n : ℕ} (size : Fintype.card C = 2 ^ n) :
    ∃ addr : ℕ → C → (Fin n → Bool),
      (∀ c d, addr 0 c = addr 0 d) ∧ Function.Injective (addr n) ∧
      ∀ i < n, ∃ (I : Type) (_ : Fintype I) (pair : C ≃ I × Bool),
        (∀ c d, (pair c).1 = (pair d).1 → addr i c = addr i d) ∧
        ∀ c d, addr (i + 1) c = addr (i + 1) d →
          addr i c = addr i d ∧ (pair c).2 = (pair d).2 := by
  let e : C ≃ (Fin n → Bool) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, size])
  let addr (i : ℕ) (c : C) (k : Fin n) := if k.val < i then e c k else false
  have prefix_eq (i : ℕ) (c d : C) :
      addr i c = addr i d ↔ ∀ k : Fin n, k.val < i → e c k = e d k := by
    constructor
    · intro h k hk
      simpa only [addr, hk, ite_true] using congrFun h k
    · intro h
      funext k
      by_cases hk : k.val < i
      · simpa only [addr, hk, ite_true] using h k hk
      · simp only [addr, hk, ite_false]
  refine ⟨addr, ?_, ?_, ?_⟩
  · exact fun c d => (prefix_eq 0 c d).mpr fun _ hk => (Nat.not_lt_zero _ hk).elim
  · intro c d h
    exact e.injective (funext fun k => (prefix_eq n c d).mp h k k.isLt)
  · intro i hi
    let k : Fin n := ⟨i, hi⟩
    let I := {j : Fin n // j ≠ k} → Bool
    let pair : C ≃ I × Bool :=
      (e.trans (Equiv.funSplitAt k Bool)).trans (Equiv.prodComm _ _)
    refine ⟨I, inferInstance, pair, ?_, ?_⟩
    · intro c d same
      apply (prefix_eq i c d).mpr
      intro j hj
      have ne : j ≠ k := fun eq => (Nat.ne_of_lt hj) (congrArg Fin.val eq)
      exact congrFun same ⟨j, ne⟩
    · intro c d same
      have agree := (prefix_eq (i + 1) c d).mp same
      exact ⟨(prefix_eq i c d).mpr fun j hj => agree j (Nat.lt_succ_of_lt hj),
        agree k (Nat.lt_succ_self i)⟩

end TotalColoring.Kempe
