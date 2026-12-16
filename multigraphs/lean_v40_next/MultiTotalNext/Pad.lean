import MultiTotalNext.PadNames

/-!
## Lemma 6.4. Padding with prescribed degrees

Use the balanced rows from the simple-graph proof. The sides of the
bipartition are tagged, so their original types need not be disjoint.
-/

namespace MultiTotal

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {X Z : Type} [Fintype X] [Fintype Z] {N d k : ℕ} {h : X → ℕ}

structure PadSpec (N d : ℕ) (h : X → ℕ) (J : SimpleGraph (X ⊕ Z)) : Prop where
  bipartite : J.IsBipartiteWith {v | v.isLeft} {v | v.isRight}
  simple : (simpleNames J).mu ≤ 1
  long : ∀ x, (simpleNames J).deg (.inl x) + h x = d
  short : ∀ z, (simpleNames J).deg (.inr z) = d
  sparse : ∀ U : Finset (X ⊕ Z), U.Nonempty → U.card ≤ N * d →
    2 * (((simpleNames J).inside U).card : ℝ) < 1 / 20 * d * U.card
  order : Fintype.card (X ⊕ Z) ≤ 2001 * N * d
  minimum : ∀ v, 9 / 10 * (d : ℝ) ≤ (simpleNames J).deg v

theorem pad_ready (r : Ready N d) (long : Fintype.card X = 1000 * N * d)
    (cap : ∀ x, (h x : ℝ) ≤ d / 10000 + 1) (total : ∑ x, h x = k * d)
    (short : Fintype.card Z = Fintype.card X - k) :
    ∃ J : SimpleGraph (X ⊕ Z), PadSpec N d h J := by
  have data : Data N d k h := by
    refine ⟨?_, cap, total⟩
    have eq : 1000 * (N : ℝ) * d = ((1000 * N * d : ℕ) : ℝ) := by simp
    rw [long, sideOrder, eq, Nat.ceil_natCast]
  obtain ⟨F, p⟩ := padding r data short
  refine ⟨virtual F, virtual_bipartite F, simpleNames_mu _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [simpleNames_deg]
    exact p.long x
  · intro z
    rw [simpleNames_deg]
    exact p.short z
  · intro U ne sm
    rw [simpleNames_inside]
    have lt := p.sparse U ne (by exact_mod_cast sm)
    linarith only [lt]
  · exact_mod_cast data.order r short
  · intro v
    rw [simpleNames_deg]
    exact p.minimum r data v

/-- Lemma 6.4. One degree threshold works for every part of every input. -/
theorem lemma_6_4 (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ {X Z : Type} [Fintype X] [Fintype Z] {k : ℕ} {h : X → ℕ},
      Fintype.card X = 1000 * N * d → (∀ x, (h x : ℝ) ≤ d / 10000 + 1) →
      (∑ x, h x) = k * d → Fintype.card Z = Fintype.card X - k →
      ∃ J : SimpleGraph (X ⊕ Z), PadSpec N d h J := by
  obtain ⟨D, ready⟩ := eventually_ready (L := N) (by exact_mod_cast hN)
  exact ⟨D, fun d hd _ _ _ _ _ _ => pad_ready (ready d hd)⟩

end
end MultiTotal
