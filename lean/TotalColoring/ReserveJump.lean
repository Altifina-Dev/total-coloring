import TotalColoring.ReserveInitial
import TotalColoring.ReserveRestrict
import TotalColoring.ReserveFactors

/-! Project the reserved jump factor. The extra class for
artificial edges lets all original incidence classes use the
same error bound. -/

namespace TotalColoring.Reserve

open Finset Split Restore

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {d t N j k h : ℕ} {β L : ℝ} {T : Finset (Finset V)}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P R H : SimpleGraph (Bool × V)} [DecidableRel P.Adj] [DecidableRel R.Adj]
    [DecidableRel H.Adj] {lab : V → V → I}

def label (lab : V → V → I) (x y : Bool × V) : Option I :=
  if x.1 = y.1 then some (lab x.2 y.2) else none

structure Jump (G Q : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (lab : V → V → I) (d N j : ℕ) : Prop where
  sub : Q ≤ G
  degree : ∀ x, share j * d - 4 ≤ Q.degree x ∧ (Q.degree x : ℝ) ≤ share j * d
  close : ∀ S : Finset V, S.card ≤ N →
    |edges Q S - share j * edges G S| ≤ 23 * err d * S.card
  classes : ∀ x c, |(classCount Q lab x c : ℝ) - share j * classCount G lab x c| ≤ 5

theorem jump (start : Doubled G P T d t L)
    (pair : Factors P R H (label lab) d N j k h β)
    (dp : 1 ≤ d) (hj : 2 ≤ j) (i : Bool) :
    Jump G (restrict i R) lab d N j := by
  obtain ⟨pos, small⟩ := share_small hj
  refine ⟨fun _ _ h => start.sub i (pair.jump h), ?_, ?_, ?_⟩
  · intro x
    have est := restrict_degree i P R pair.jump (start.one i) x
    rw [pair.regR] at est
    have le : k ≤ (restrict i R).degree x + 1 := by omega
    have ge : (restrict i R).degree x ≤ k := by omega
    have upper := Nat.cast_le (α := ℝ) |>.mpr le
    rw [Nat.cast_add, Nat.cast_one] at upper
    exact ⟨by linarith only [upper, pair.degrees.low],
      (Nat.cast_le.mpr ge).trans pair.degrees.high⟩
  · exact restrict_edges i G P R (start.sub i) (start.lost i) dp pos.le
      (by linarith only [small]) pair.closeR
  · intro x c
    have est := restrict_class i G P R pair.jump (start.sub i) (start.lost i)
      (fun a b => some (lab a b)) (label lab) (some c) (by simp [label])
      (fun _ _ _ ne => by simp [label, ne]) pos.le small pair.classes x
    simpa only [classCount, Option.some.injEq] using est

end TotalColoring.Reserve
