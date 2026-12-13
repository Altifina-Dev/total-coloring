import TotalColoring.ReserveSplit
import TotalColoring.ReserveScale
import TotalColoring.ReserveDegrees
import TotalColoring.RoundStart

/-! Reserve the jump factor before the tests on the early
matchings are chosen. Both factors inherit the small-set gap. -/

namespace TotalColoring.Reserve

open Finset Split

structure Factors {V I : Type} [Fintype V] [DecidableEq I]
    (G R H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj] [DecidableRel H.Adj]
    (lab : V → V → I) (d N j k h : ℕ) (β : ℝ) : Prop where
  degrees : Degrees d j k h
  jump : R ≤ G
  start : H ≤ G
  sep : Disjoint R H
  regR : R.IsRegularOfDegree k
  regH : H.IsRegularOfDegree h
  classes : ∀ x i, |(classCount R lab x i : ℝ) - share j * classCount G lab x i| ≤ 4
  closeR : ∀ S : Finset V, S.card ≤ N →
    |edges R S - share j * edges G S| ≤ 22 * err d * S.card
  closeH : ∀ S : Finset V, S.card ≤ N →
    |edges H S - (1 - share j) * edges G S| ≤ 22 * err d * S.card
  gapR : Gap R k N (β/2)
  gapH : Gap H h N (β/2)

theorem factors (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (j : ℕ) (hj : 2 ≤ j) (β L : ℝ) (bp : 0 < β) (le : β ≤ 1) (lp : 0 < L) :
    ∃ B : ℕ, ∀ d ≥ B, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (lab : V → V → I) {t N : ℕ},
      G.IsRegularOfDegree t → Even t → t ≤ d → d ≤ t + 1 → (N : ℝ) ≤ L*d →
      Initial G d N β →
      ∃ (R H : SimpleGraph V) (_ : DecidableRel R.Adj) (_ : DecidableRel H.Adj)
        (k h : ℕ), Factors G R H lab d N j k h β := by
  obtain ⟨B, split⟩ := division I L lp
  obtain ⟨C, scale'⟩ := Reserve.scale j β bp
  refine ⟨max B C, ?_⟩
  intro d hd V _ _ G _ lab t N reg even td dt cap start
  obtain ⟨db, dc⟩ := max_le_iff.mp hd
  obtain ⟨k, ke, lo, hi⟩ := Round.even_floor t j
  obtain ⟨lg, pos, budget, limit⟩ := scale' d dc t k dt lo hi
  obtain ⟨R, H, dr, dh, jump, sub, sep, rr, rh, classes, smallR, smallH⟩ :=
    jump_split G reg even (split d db) cap td lab j k ke pos lo hi lg budget
  have ds := degrees hj ke td dt lo hi
  obtain ⟨sp, sl⟩ := share_small hj
  refine ⟨R, H, dr, dh, k, _, ds, jump, sub, sep, rr, rh, ?_, smallR, smallH, ?_, ?_⟩
  · intro x i
    simpa only [share, div_eq_mul_inv, one_mul, mul_comm] using classes x i
  · have one : (1:ℝ) ≤ ((2^j:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ (2:ℕ)^j by exact Nat.one_le_pow _ _ (by decide))
    exact gap (σ := share j) start bp le sp.le (by linarith only [sl]) le_rfl
      (by linarith only [ds.low, one]) limit smallR
  · exact gap start bp le (show 0 ≤ 1 - share j by linarith only [sl])
      (by linarith only [sp]) ds.kh (by linarith only [ds.restLow]) limit smallH

end TotalColoring.Reserve
