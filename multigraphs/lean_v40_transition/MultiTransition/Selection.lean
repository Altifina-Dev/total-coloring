import MultiTransition.Cuts
import MultiTransition.SignMean
import MultiTransition.Inside
import MultiTransition.Ratio
import MultiTransition.Approx

/-! All normalized counts after removing one full batch of
matchings. The denominator is already the target degree. Only the
restoration costs remain to be added to these estimates. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Entry TotalColoring.Round

structure Payment (p j k N D q g : ℕ) (z η u v : ℝ) : Prop where
  vn : 0 ≤ v
  point : 17*err D+(a₁ p z+1) ≤ u*((g-q:ℕ):ℝ)
  sign : 34*err D+(a₁ p z + 2*η*q/N + 1) ≤ (u+v)*((g-q:ℕ):ℝ)
  cut : cutCost p j k D z ≤ u*((g-q:ℕ):ℝ)
  mass : 7*Real.sqrt N*eighth D+(3*err D+1) ≤ u*((g-q:ℕ):ℝ)

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}
    [Fintype E] {F : Fin q → Finset E} {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)
    [DecidableEq J] {η u v b' e' : ℝ}

set_option maxHeartbeats 2200000 in
theorem selection (h : T.Supply A F k)
    (tr : T.Track A g j b e) (gr : T.Ground j b η)
    (tracks : ∀ i, T.Track (F i) k j b' e')
    (trim : P.Good A (univ.biUnion F) g (q*k) T.n z)
    (kp : 0 < k) (post : q < g) (gd : g ≤ T.D) (np : 0 < N) (sz : T.n = N*T.D)
    (zp : 0 < z) (small : j*b+e ≤ 1) (bn' : 0 ≤ b') (small' : j*b'+e' ≤ 1)
    (cap : ∀ x, (G.star A x).card ≤ g)
    (star : Stars P A W) (parts : ∀ i, (part P i false).Nonempty →
      part P i true ∈ H ∧ part P i false ∈ H)
    (test : ∀ I : Finset J, I.Nonempty → I.card ≤ j → Joined P I → boundary P A I ∈ U)
    (pay : Payment p j k N T.D q g z η u v) :
    Approx T (A \ univ.biUnion s.kept) (g-q) j (b+v) (e+u) := by
  have gp : 0 < g := by omega
  have qd := post.le.trans gd
  have qn := qd.trans gr.dn
  have nt := gr.dp.trans_le gr.dn
  have sub := kept_sub s h
  have bn := gr.bn
  have one : 1 ≤ j := by have := gr.many; have := gr.mp; omega
  have slack : b+e ≤ 1 := by
    linarith only [small,le_mul_of_one_le_left bn (Nat.one_le_cast.mpr one : (1:ℝ) ≤ j)]
  have point {x : V} {f : Finset E → ℕ} (loc : Entry.AtVertex G x f) :=
    local_ratio (e := e) s h kp post qn nt zp cap pay.point loc
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx i => point (x := x) (f := fun S => P.cl S x i) (at_class P x i) (star.classes x hx i)
      (trim.classes x hx i) (tr.classes x hx i)
  · exact fun x hx => point (x := x) (f := fun S => (P.bag S x).card) (at_bag P x) (star.bags x hx) (trim.bags x hx) (tr.bags x hx)
  · exact fun x => point (x := x) (f := fun S => (G.star S x).card) (at_degree G x) (star.degree x) (trim.degree x) (tr.degree x)
  · exact fun x hx => point (x := x) (f := fun S => P.count S (.reps x)) (at_reps P x) (star.reps x hx) (trim.cells (.reps x)) (tr.reps x hx)
  · exact fun x hx i => point (x := x) (f := fun S => P.count S (.group x i)) (at_group P x i) (star.group x hx i) (trim.cells (.group x i)) (tr.group x hx i)
  · exact fun x hx i => point (x := x) (f := fun S => P.count S (.into x i)) (at_into P x i) (star.into x hx i) (trim.cells (.into x i)) (tr.into x hx i)
  · intro i ne
    obtain ⟨l,r⟩ := parts i ne
    have est := signed_bound s h trim tr gr kp gp qd sz np zp slack i ne l r
    rw [signed_sub P sub]
    exact (residual_ratio post (tr.signs i ne) est pay.sign).trans_eq (by ring)
  · intro I few
    have est := cut_bound s h tr tracks trim kp gp qn nt zp bn small bn' small' test I few
    rw [wall_sub P sub]
    have price := mul_le_mul_of_nonneg_right pay.cut
      (show 0 ≤ 1+P.wall T.A I/T.D by unfold Plan.wall; positivity)
    rw [mul_right_comm u] at price
    refine (residual_ratio post (tr.cuts I few) est price).trans ?_
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) pay.vn]
  · intro S hs ss
    have est := inside_selection s h S hs ss sz trim kp gp gd qn nt cap
    rw [inside_sub G S sub]
    have price := mul_le_mul_of_nonneg_right pay.mass (Nat.cast_nonneg (α := ℝ) S.card)
    rw [mul_right_comm u] at price
    exact (residual_ratio post (tr.induced S hs ss) est price).trans_eq (by ring)

end
end MultiTotal.Transition
