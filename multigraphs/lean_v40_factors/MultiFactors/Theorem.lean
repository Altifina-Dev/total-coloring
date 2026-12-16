import MultiFactors.Estimates
import MultiFactors.Signs

/-! Initial matching and temporary stage of Proposition 14.3.
All tests are fixed before the matching choice, including in
the last stage when fewer factors are used. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor Rounding TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}


variable [Fintype E] [Fintype J] [Fintype C] [DecidableEq C]
    {T} {A : Finset E} {d j n a N : ℕ} {b η z L : ℝ}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}

theorem Ground.preliminary (o : T.Ground j b η) (original : T.Original)
    (legal : T.Legal T.A) (rate : (T.μ:ℝ) ≤ T.g*T.D) (fits : (T.budget T.A T.D).Fits)
    (ready : PickAt T.D a T.μ N) (tests : T.Tests a N H W U) :
    ∃ M ⊆ T.A, G.Matching M ∧ ∀ S ∈ H, S ⊆ P.X ∪ P.W →
      losses (G.view M) S ≤ (S.card:ℝ)/T.n + 17*err T.D := by
  obtain ⟨base,law⟩ := o.start original legal rate fits
  have supply : T.Supply T.A (fun _ : Fin 1 => T.A) T.D :=
    ⟨fun _ => Subset.refl _,fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,
      fun _ => base,fun _ => law⟩
  obtain ⟨s⟩ := supply.select ready o.dp tests
  refine ⟨s.kept 0,(s.good 0).1,(s.good 0).2,?_⟩
  intro S hs sub
  have hit := (abs_le.mp (s.missed supply hs sub)).2
  rw [Fintype.sum_unique,Nat.cast_one,one_mul] at hit
  exact (sub_le_iff_le_add'.mp hit)

variable [DecidableEq J]

theorem Track.stage (h : T.Track A d j b (tolerance T.D)) (o : T.Ground j b η)
    (original : T.Original) (legal : T.Legal A) (width : Width p j T.D n z L)
    (start : 10*z*T.D ≤ (d:ℝ)) (high : d ≤ T.D) (size : (T.n:ℝ) ≤ L*T.D)
    (de : Even d) (scale : T.ε = tolerance T.D + tolerance T.D)
    (zn : z ≤ 0.1)
    (bags : ∀ x ∈ P.W, 2*z+tolerance T.D ≤ ((P.bag T.A x).card:ℝ)/T.D)
    (rate : (T.μ:ℝ) ≤ T.g*(Real.log T.D)^5)
    (ok : ∀ k : ℕ, (Real.log T.D)^5 ≤ k → (T.budget T.A k).Fits)
    (ready : PickAt T.D a T.μ N) (tests : T.Tests a N H W U) :
    let k := stageDegree d (2^n)
    0 < k ∧ Even k ∧ (Real.log T.D)^5 ≤ k ∧ 6*z*stageCount T.D ≤ (k:ℝ) ∧
      k ≤ 2*stageCount T.D ∧ 2^n*k + 2*(2^n) ≤ d ∧ d < 2^n*k + 4*(2^n) ∧
      ∃ F : Fin (2^n) → Finset E, T.Supply A F k ∧
        (∀ i, T.Track (F i) k j b T.ε) ∧
        P.Good A (univ.biUnion F) d (2^n*k) T.n z ∧
        P.Good A (A \ univ.biUnion F) d (d-2^n*k) T.n z ∧
        Nonempty (T.Selection F k N H W U) ∧
        ∀ r ≤ 2^n, ∃ f : Fin r ↪ Fin (2^n), Nonempty (T.Selection (F ∘ f) k N H W U) := by
  obtain ⟨kp,ev,lg,lo,up,gap,left,F,supply,tracks,trim,rest⟩ :=
    h.supply o original legal width start high size de scale zn bags rate ok
  have qd : 2^n ≤ T.D := le_trans (by omega) high
  refine ⟨kp,ev,lg,lo,up,gap,left,F,supply,tracks,trim,rest,supply.select ready qd tests,?_⟩
  intro r hr
  let f : Fin r ↪ Fin (2^n) := ⟨Fin.castLE hr,fun _ _ eq => Fin.ext (congrArg (fun x : Fin (2^n) => x.val) eq)⟩
  exact ⟨f,(supply.take f).select ready (hr.trans qd) tests⟩

end
end MultiTotal.Division.Frame
