import MultiTransition.Local
import MultiTransition.Components
import MultiTransition.CutMean

/-! Obtain the estimates on all cell cuts from the tests of
connected sets of cells. Each tested cut is restricted to the
working names before taking the sample. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}
    [Fintype E] {F : Fin q → Finset E} {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)
    [DecidableEq J] {η : ℝ}

theorem connected_bound (h : T.Supply A F k)
    (tr : ∀ i, T.Track (F i) k j b e)
    (kp : 0 < k) (bn : 0 ≤ b) (small : j*b+e ≤ 1)
    (test : ∀ I : Finset J, I.Nonempty → I.card ≤ j → Joined P I → boundary P A I ∈ U)
    (I : Finset J) (few : I.card ≤ j) :
    |P.wall (univ.biUnion s.kept) I - (1-1/(T.n:ℝ))/k * P.wall (univ.biUnion F) I| ≤
      44*k*err T.D * (I.card+P.wall T.A I/T.D) := by
  refine components P (by unfold err; positivity) ?_ I few
  intro I ne size conn
  have cap (c : Fin q) : (((F c) ∩ boundary P A I).card:ℝ) ≤
      2*k*(1+P.wall T.A I/T.D) := by
    rw [inter_comm,boundary_inter P (h.sub c),boundary_eq]
    exact cut_cap (tr c) kp bn small I size
  have tn : 0 ≤ P.wall T.A I/T.D := by unfold Plan.wall; positivity
  have bound := s.cut_bound h (test I ne size conn) tn cap
  have all : univ.biUnion F ⊆ A := biUnion_subset.mpr fun i _ => h.sub i
  have keep : univ.biUnion s.kept ⊆ A :=
    biUnion_subset.mpr fun i _ => (s.good i).1.trans (h.sub i)
  rw [usage_card,boundary_inter P keep,boundary_inter P all,
    boundary_eq,boundary_eq] at bound
  exact bound.trans_eq (by ring)

def cutCost (p j k D : ℕ) (z : ℝ) :=
  44*k*err D*(j+1) + (trimCost p j z + 2)

theorem cut_bound {b' e' : ℝ} (h : T.Supply A F k)
    (tr : T.Track A g j b e) (tracks : ∀ i, T.Track (F i) k j b' e')
    (trim : P.Good A (univ.biUnion F) g (q*k) T.n z)
    (kp : 0 < k) (gp : 0 < g) (qn : q ≤ T.n) (np : 0 < T.n)
    (zp : 0 < z) (bn : 0 ≤ b) (small : j*b+e ≤ 1) (bn' : 0 ≤ b') (small' : j*b'+e' ≤ 1)
    (test : ∀ I : Finset J, I.Nonempty → I.card ≤ j → Joined P I → boundary P A I ∈ U)
    (I : Finset J) (few : I.card ≤ j) :
    |P.wall (univ.biUnion s.kept) I - (q:ℝ)/g * P.wall A I| ≤
      cutCost p j k T.D z * (1+P.wall T.A I/T.D) := by
  have bound := connected_bound s h tracks kp bn' small' test I few
  have mean := cut_mean tr trim kp gp qn np zp bn small I few
  refine (abs_sub_le _ _ _).trans ((add_le_add bound mean).trans ?_)
  unfold cutCost
  rw [add_mul _ (trimCost p j z + 2),mul_assoc (44*(k:ℝ)*err T.D)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by unfold err; positivity)) le_rfl
  have tn : 0 ≤ P.wall T.A I/T.D := by unfold Plan.wall; positivity
  linarith only [Nat.cast_le (α := ℝ) |>.mpr few,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) tn]

end
end MultiTotal.Transition
