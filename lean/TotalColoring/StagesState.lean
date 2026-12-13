import TotalColoring.StagesSchedule
import TotalColoring.StagesLoad

/-! The stage counter increases by one at every restoration. The
forbidden graph contains all earlier edges, including any earlier
virtual edges that are no longer in the current graph. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K]
    {d N t r p j l : ℕ} {L β γ : ℝ} {J : Fin r → SimpleGraph V}
    {G D F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel D.Adj]
    [DecidableRel F.Adj] {A : Finset (Finset V)} {Y Z U : K → Finset V}
    {X : V → Finset V}

structure State (G D F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    [DecidableRel F.Adj] (d N j l t r : ℕ) (β γ : ℝ) : Prop where
  budget : l * 2 ^ j + r ≤ d
  width : r ≤ t
  stop : γ*d/2 ≤ ((t-r : ℕ) : ℝ)
  td : t ≤ d
  even : Even t
  reg : G.IsRegularOfDegree t
  gap : Gap G t N (margin d l β)
  sub : G ≤ F
  low : ∀ x, (F.degree x : ℝ) ≤ d + cost d l
  spent : ∀ x, (excess G D x : ℝ) ≤ cost d l

variable (sch : Schedule d p j β γ L)
    (lay : Layout D A Y Z U X d p N γ)
    (dn : d ≤ N) (cap : (N : ℝ) ≤ L * d)
    (st : State G D F d N j l t r β γ)

include sch lay dn cap st

omit [Fintype K] in
theorem State.pick {s : ℕ} (limit : s ≤ 2 ^ j) :
    ∃ J : Fin s → SimpleGraph V, Picked G A d N j t s L J := by
  have pos := st.stop.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  have small := (sch.room l ((Nat.le_add_right _ _).trans st.budget)).2.1
  refine sch.pick t N s pos st.td st.even (sch.dp.trans_le dn) cap limit G A
    st.reg ?_ lay.fam.few lay.fam.singles lay.fam.size
  intro S hs
  exact (st.gap S hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left small _) (by positivity)) (by positivity))

theorem State.next (enough : 2 ^ j ≤ r) {M : Fin (2 ^ j) → SimpleGraph V}
    (pick : Picked G A d N j t (2 ^ j) L M) :
    ∃ (H : SimpleGraph (Copies d × V)) (_ : DecidableRel H.Adj),
      Step G F H A Y Z U X M t N (margin d l β) β γ ∧
      State H (clone (Copies d) D) (clone (Copies d) F ⊔ H)
        d N j (l+1) (t - 2^j) (r - 2^j) β γ := by
  have budget := st.budget
  have spent : l * 2 ^ j ≤ d := by omega
  obtain ⟨allow, lim⟩ := sch.space l spent
  obtain ⟨gn, _, gl⟩ := sch.room l spent
  have low (x) : F.degree x ≤ 2*d := by
    have le : (F.degree x : ℝ) ≤ 2*d := by linarith only [st.low x, lim]
    exact_mod_cast le
  have after := st.stop.trans (Nat.cast_le.mpr (Nat.sub_le_sub_left enough t))
  obtain ⟨H, adj, step⟩ := sch.restore G D F lay pick rfl sch.width dn cap
    (enough.trans st.width) st.td after st.reg st.gap gn gl st.sub low
    (fun x => (st.spent x).trans allow)
  have next_cost : cost d (l+1) = cost d l + 5 * err d := by
    unfold cost
    push_cast
    ring
  refine ⟨H, adj, step, ?_, Nat.sub_le_sub_right st.width _, ?_,
    (Nat.sub_le _ _).trans st.td, ?_, step.reg, ?_, le_sup_right, ?_, ?_⟩
  · rw [Nat.add_mul, one_mul]
    omega
  · rw [show t - 2 ^ j - (r - 2 ^ j) = t - r by omega]
    exact st.stop
  · obtain ⟨m, hm⟩ := st.even
    obtain ⟨n, hn⟩ := sch.even
    exact ⟨m - n, by omega⟩
  · rw [show margin d (l+1) β = margin d l β - dropGap β d by
      unfold margin; push_cast; ring]
    exact step.gap
  · intro z
    rw [next_cost]
    linarith only [(step_envelope D step st.sub z).1, st.low z.2]
  · intro z
    rw [next_cost]
    exact (step_envelope D step st.sub z).2.trans (add_le_add (st.spent z.2) le_rfl)

end
end TotalColoring.Stages
