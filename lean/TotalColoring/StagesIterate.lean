import TotalColoring.StagesState
import TotalColoring.StagesCombine
import TotalColoring.StagesTerminal

/-! Section 5. Strong induction on the number of colors still
needed allows the vertex type and the set of blocks to change
after each restoration. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

variable {d N p j : ℕ} {L β γ : ℝ}

theorem iterate (sch : Schedule d p j β γ L)
    (dn : d ≤ N) (cap : (N : ℝ) ≤ L * d) (r : ℕ) :
    ∀ {V K : Type} [Fintype V] [DecidableEq V] [Fintype K]
      (G D F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj] [DecidableRel F.Adj]
      {A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V} {t l : ℕ},
      Layout D A Y Z U X d p N γ → State G D F d N j l t r β γ →
      ∃ (n : ℕ) (J : Fin r → SimpleGraph V) (a : V → ℕ),
        0 < n ∧ (n-1) * 2 ^ j ≤ r ∧ Output G F A Y Z U X J a d N n γ := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V K _ _ _ G D F _ _ _ A Y Z U X t l lay st
    by_cases small : r ≤ 2 ^ j
    · obtain ⟨J, pick⟩ := State.pick sch lay dn cap st small
      exact ⟨1, J, _, by decide, by simp, terminal pick sch.gp⟩
    have enough := le_of_not_ge small
    obtain ⟨J, pick⟩ := State.pick sch lay dn cap st (le_refl (2 ^ j))
    obtain ⟨H, adj, step, next⟩ := State.next sch lay dn cap st enough pick
    have pos : 0 < (2:ℕ)^j := by positivity
    have short : r - 2 ^ j < r := Nat.sub_lt (pos.trans_le enough) pos
    obtain ⟨n, M, a, pos, size, later⟩ := ih _ short H _ _ (lay.copies (Copies d)) next
    obtain ⟨J', a', out⟩ := combine pick step later st.sub (false, ⟨0, sch.dp⟩)
    have extend : ∃ (J'' : Fin r → SimpleGraph V),
        Output G F A Y Z U X J'' a' d N (n+1) γ := by
      have ex : ∃ (J'' : Fin (2 ^ j + (r-2^j)) → SimpleGraph V),
          Output G F A Y Z U X J'' a' d N (n+1) γ := ⟨J', out⟩
      rwa [Nat.add_sub_of_le enough] at ex
    obtain ⟨J'', ok⟩ := extend
    refine ⟨n+1, J'', a', by omega, ?_, ok⟩
    have eq : n * 2 ^ j = (n-1) * 2 ^ j + 2 ^ j := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
    rw [Nat.add_sub_cancel, eq]
    omega

end TotalColoring.Stages
