import TotalColoring.EdmondsGlue
import TotalColoring.EdmondsPeel
import TotalColoring.EdmondsTutte

/-! The perfect matching polytope for finitely many edge names.
Use induction on the vertex count, then on the positive support.
A new tight cut can be used immediately in the outer induction. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {l r : E → V} {w : E → ℝ}

theorem Feasible.decompose (h : Feasible l r w) : Decomposes l r w := by
  suffices all : ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] {a b : E → W} {u : E → ℝ},
      Fintype.card W = n → Feasible a b u → Decomposes a b u from all _ rfl h
  clear h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ a b u size hu
    have reduce {z : E → ℝ} (hz : Feasible a b z) (S : Finset W)
        (odd : Odd S.card) (big : 1 < S.card) (small : S.card + 1 < Fintype.card W)
        (eq : wt z (cross a b S) = 1) : Decomposes a b z := by
      have oc : Odd Sᶜ.card := by
        have even := hz.even
        rw [Nat.even_iff] at even
        rw [Nat.odd_iff] at odd
        rw [Nat.odd_iff, card_compl]
        omega
      apply glue S
      · apply ih _ _ rfl (hz.contract S odd eq)
        rw [Fintype.card_option, Fintype.card_coe]
        omega
      · apply ih _ _ rfl (hz.contract Sᶜ oc (by rwa [cross_compl]))
        rw [Fintype.card_option, Fintype.card_coe, card_compl]
        omega
    generalize bound : (univ.filter fun e => 0 < u e).card = m
    induction m using Nat.strong_induction_on generalizing u with
    | h m inner =>
      by_cases loose : ∀ S : Finset W, Odd S.card → 1 < S.card → S.card + 1 < Fintype.card W →
          1 < wt u (cross a b S)
      · obtain ⟨M, hm⟩ := hu.perfect
        rcases hu.peel loose hm with done | ⟨z, hz, mix, smaller | tight⟩
        · exact done
        · apply mix
          exact inner _ ((card_lt_card smaller).trans_eq bound) hz rfl
        · obtain ⟨S, odd, big, small, eq⟩ := tight
          exact mix (reduce hz S odd big small eq)
      · push Not at loose
        obtain ⟨S, odd, big, small, le⟩ := loose
        exact reduce hu S odd big small (le_antisymm le (hu.cut S odd))

end
end TotalColoring.Edmonds
