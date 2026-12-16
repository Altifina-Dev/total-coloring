import MultiSplit.Internal

/-!
The internal part can be halved first. On the complement any
halving will do for induced edge counts, so the remaining choices
are available to control all the weighted tests.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {d k N n : ℕ} {s : ℝ} (G : Graph V E)

theorem reserve {A : Finset E}
    (sc : Scale (Fintype.card I) d k N s n) (reg : ∀ x, (G.star A x).card ≤ k)
    (X : Finset V) (l r : E → Bool × V × I) (apart : ∀ e f, l e ≠ r f)
    (ends : ∀ e, G.Joins e (l e).2.1 (r e).2.1) :
    ∃ B ⊆ part G A X, ∃ U, Half (incidence l r) B U ∧
      ∀ T ⊆ A \ B, ∀ S ⊆ X, S.card ≤ N →
        |deviation A (U ∪ T) (inSet G S)| ≤ (s ^ 3 + 4 * Fintype.card I) * S.card := by
  obtain ⟨B,hB,ev,sp⟩ := maximal_even (incidence l r) (part G A X) (4*n)
  have sub : B ⊆ A := hB.trans (filter_subset _ _)
  have regB (x) : (G.star B x).card ≤ k :=
    (card_le_card (show G.star B x ⊆ G.star A x from
      fun _ he => G.mem_star.mpr ⟨sub (G.mem_star.mp he).1,(G.mem_star.mp he).2⟩)).trans (reg x)
  obtain ⟨U,hu,near⟩ := internal G sc regB l r apart ends ev
  refine ⟨B,hB,U,hu,?_⟩
  intro T ht S inside cap
  have sm := sparse_count G l r apart ends _ sp le_rfl S
    ((Nat.mul_le_mul_left _ cap).trans_lt sc.size)
  have same : part G (A \ B) S = part G (part G A X \ B) S := by
    ext e
    simp only [part,mem_filter,mem_sdiff,inSet]
    exact ⟨fun h => ⟨⟨⟨h.1.1,inside h.2.1,inside h.2.2⟩,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩⟩
  have tail := dev_bound ht (inSet G S)
  rw [mass_part, same, ← mass_part] at tail
  have eq := dev_union hu.1 ht (apart_diff A B) (inSet G S)
  rw [union_sdiff_of_subset sub] at eq
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add (near S cap) (tail.trans sm)).trans ?_)
  exact le_of_eq (by ring)

end
end MultiTotal.Division
