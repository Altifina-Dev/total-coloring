import TotalColoring.StagesOriginal
import TotalColoring.StagesEarly
import TotalColoring.ReserveJump

/-! The jump factor is fixed before the layout of vertex tests.
Only the small family T for the odd-degree reduction is needed
when the jump factor is chosen. -/

namespace TotalColoring.Stages

open Finset Split Round Restore Reserve
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]

def Supply (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Finset V))
    (lab : V → V → I) (d p N j : ℕ) (γ L : ℝ) :=
  ∃ (R : SimpleGraph V) (_ : DecidableRel R.Adj), Jump G R lab d N j ∧
    ∀ {K : Type} [Fintype K] {A : Finset (Finset V)} {Y Z U : K → Finset V}
      {X : V → Finset V} {r : ℕ}, Layout G A Y Z U X d p N γ →
      (r : ℝ) + γ*d ≤ d + 2 →
      ∃ (n : ℕ) (J : Fin r → SimpleGraph V) (a w : V → ℕ),
        0 < n ∧ (n : ℝ) ≤ 3 * (Real.log d)^6 ∧ Original G R T A Y Z U X J a w d N n γ L

private theorem reserve_room {j d k h r : ℕ} {γ : ℝ} (ds : Degrees d j k h)
    (share_eq : share j = γ / 4) (gp : 0 < γ)
    (big : 4 * (2 * ((2^j:ℕ):ℝ) + 2) / γ ≤ d)
    (count : (r : ℝ) + γ*d ≤ d + 2) :
    r ≤ h ∧ γ*d/2 ≤ ((h-r : ℕ) : ℝ) := by
  have lower := ds.restLow
  rw [share_eq] at lower
  have stop : γ*d/2 ≤ (h : ℝ) - r := by
    linarith only [lower, count, (div_le_iff₀ gp).mp big]
  have le : r ≤ h := Nat.cast_le (α := ℝ) |>.mp
    (by linarith only [stop, mul_nonneg gp.le (Nat.cast_nonneg (α := ℝ) d)])
  exact ⟨le, by rwa [Nat.cast_sub le]⟩

theorem supply (I : Type) [Fintype I] [DecidableEq I] (p j : ℕ) (β γ L : ℝ)
    (three : 3 ≤ p) (hj : 2 ≤ j) (share_eq : share j = γ / 4)
    (bp : 0 < β) (le : β ≤ 1) (gp : 0 < γ) (lp : 0 < L) :
    ∃ B : ℕ, ∀ d ≥ B, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Finset V)) (lab : V → V → I)
      {N : ℕ}, d ≤ N → (N : ℝ) ≤ L*d → G.IsRegularOfDegree d → Gap G d N β →
      (Odd d → EvenHost.Admits G d L T) → Supply G T lab d p N j γ L := by
  obtain ⟨B, divide⟩ := factors (Option I) j hj β L bp le lp
  obtain ⟨C, run⟩ := early p β γ L three bp le gp lp
  obtain ⟨E, large⟩ := exists_nat_ge (4 * (2 * ((2^j:ℕ):ℝ) + 2) / γ)
  refine ⟨max (max B C) (max 1 E), ?_⟩
  intro d hd V _ _ G _ T lab N dn cap reg gap odd
  obtain ⟨bc, de⟩ := max_le_iff.mp hd
  obtain ⟨db, dc⟩ := max_le_iff.mp bc
  obtain ⟨one, big⟩ := max_le_iff.mp de
  obtain ⟨P, dp, t, start⟩ := doubled G T reg lp.le odd
  obtain ⟨R, H, dr, dh, k, h, pair⟩ := divide d db P (label lab) start.reg start.even
    start.high start.low cap (start.initial gap)
  have fixed := jump start pair one hj false
  refine ⟨restrict false R, inferInstance, fixed, ?_⟩
  intro K _ A Y Z U X r layout count
  obtain ⟨le', stop⟩ := reserve_room pair.degrees share_eq gp
    (large.trans (Nat.cast_le.mpr big)) count
  obtain ⟨n, J, a, hn, lim, later⟩ := run d dc H (clone Bool G) (clone Bool G ⊔ P)
    (layout.copies Bool) dn cap pair.regH pair.degrees.he pair.degrees.hd le' stop
    pair.gapH (pair.start.trans le_sup_right) (start.forbidden reg) (start.spent pair.start)
  have avoid (x y) (e : (restrict false R).Adj x y) : ¬ H.Adj (false,x) (false,y) :=
    SimpleGraph.disjoint_left.mp pair.sep _ _ e
  obtain ⟨M, b, w, out⟩ := original false start pair.start avoid fixed.sub later
  exact ⟨n, M, b, w, hn, lim, out⟩

end TotalColoring.Stages
