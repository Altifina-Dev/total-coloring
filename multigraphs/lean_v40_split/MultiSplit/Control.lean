import MultiTotalNext.RoundDivide

/-!
Select short even pieces as in Lemma 7.4. The input to this step
can be any even subset of the internal edges. Only an upper
bound on the degrees is needed.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V W E : Type} {R : W → E → Prop} {A : Finset E} {m d k N : ℕ} {s : ℝ}
    (G : Graph V E) (D : Pieces R A m)

private theorem capacity (A : Finset E) {k : ℕ} (reg : ∀ x, (G.star A x).card ≤ k)
    (S : Finset V) : (part G A S).card ≤ k * S.card := by
  have sub : part G A S ⊆ S.biUnion (G.star A) := by
    intro e he
    obtain ⟨h, p, _⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨G.a e, p, G.mem_star.mpr ⟨h, .inl rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  refine (sum_le_sum (fun x _ => reg x)).trans ?_
  simp [mul_comm]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem control (reg : ∀ x, (G.star A x).card ≤ k) (le : k ≤ d)
    (hd : 4 ≤ d) (one : 1 ≤ s) (scale : s ^ 4 = k) (pos : 0 < m) (tiny : m ≤ d)
    (rate : 10 * Real.log d + 2 ≤ s ^ 2 / (2 * m)) :
    ∃ f : Finset E → Bool, ∀ S ∈ connectedTests (G.view A) N,
      |score D.blocks D.a f (inSet G S)| ≤ s ^ 3 * S.card := by
  let a (S : Finset V) (b : Finset E) := D.a b (inSet G S)
  have size (S) : (uses G D S).card ≤ d * S.card :=
    (uses_bound G D S).trans ((capacity G A reg S).trans (Nat.mul_le_mul_right _ le))
  have small (S b) (hb : b ∈ uses G D S) : |a S b| ≤ m := by
    have old := (mem_filter.mp hb).1
    refine le_trans (D.bound _ old (inSet G S)) ?_
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (D.small _ old).2.2)
  have total (S) : ∑ b ∈ uses G D S, |a S b| ≤ s ^ 4 * S.card := by
    rw [scale]
    refine le_trans (sum_le_sum fun b hb => D.bound b (mem_filter.mp hb).1 (inSet G S))
      ((weight G D S).trans ?_)
    exact_mod_cast capacity G A reg S
  obtain ⟨f, good⟩ := select (N := N) (G.view A)
    (fun x => (view_degree G A x).trans ((reg x).trans le)) hd rate one
    (by positivity) (uses G D) a (scope G D) (scope_bound G D tiny)
    (read G D) size small total
  exact ⟨f, fun S hs => by rw [score_eq G D]; exact good S hs⟩

end
end MultiTotal.Division
