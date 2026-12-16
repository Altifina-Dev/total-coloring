import MultiFactors.Laws
import MultiFactors.Stage

/-! All factors of a full stage admit the matching law. Short
last stages can use any injection into this family. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}


variable [Fintype E] {T} {A : Finset E} {d j n : ℕ} {b η z L : ℝ}

omit [Fintype E] in
theorem fits (h : (T.budget A k).Fits) : (T.budget F k).Fits :=
  ⟨h.order,h.copies,h.dn,h.ln,h.links,h.eps,h.relative,h.coarse,h.tight,h.parallel,h.room⟩

variable [Fintype J] [Fintype C] [DecidableEq C]

structure Supply (T : Frame P C) (A : Finset E) (F : Fin n → Finset E)
    (k : ℕ) : Prop where
  sub : ∀ i, F i ⊆ A
  disjoint : Pairwise fun i j => Disjoint (F i) (F j)
  base : ∀ i, (T.layer (F i) k).Base
  law : ∀ i, Nonempty (T.layer (F i) k).Law

omit [Fintype J] [Fintype C] [DecidableEq C] in
theorem Supply.take {F : Fin n → Finset E} {r : ℕ}
    (h : T.Supply A F k) (f : Fin r ↪ Fin n) : T.Supply A (F ∘ f) k :=
  ⟨fun i => h.sub (f i),fun _ _ ne => h.disjoint (f.injective.ne ne),
    fun i => h.base (f i),fun i => h.law (f i)⟩

variable [DecidableEq J]

theorem Track.supply (h : T.Track A d j b (tolerance T.D)) (o : T.Ground j b η)
    (original : T.Original) (legal : T.Legal A) (width : Width p j T.D n z L)
    (start : 10*z*T.D ≤ (d:ℝ)) (high : d ≤ T.D) (size : (T.n:ℝ) ≤ L*T.D)
    (de : Even d) (scale : T.ε = tolerance T.D + tolerance T.D)
    (zn : z ≤ 0.1)
    (bags : ∀ x ∈ P.W, 2*z+tolerance T.D ≤ ((P.bag T.A x).card:ℝ)/T.D)
    (rate : (T.μ:ℝ) ≤ T.g*(Real.log T.D)^5)
    (ok : ∀ k : ℕ, (Real.log T.D)^5 ≤ k → (T.budget T.A k).Fits) :
    let k := stageDegree d (2^n)
    0 < k ∧ Even k ∧ (Real.log T.D)^5 ≤ k ∧ 6*z*stageCount T.D ≤ (k:ℝ) ∧
      k ≤ 2*stageCount T.D ∧ 2^n*k + 2*(2^n) ≤ d ∧ d < 2^n*k + 4*(2^n) ∧
      ∃ F : Fin (2^n) → Finset E, T.Supply A F k ∧
        (∀ i, T.Track (F i) k j b T.ε) ∧
        P.Good A (univ.biUnion F) d (2^n*k) T.n z ∧
        P.Good A (A \ univ.biUnion F) d (d-2^n*k) T.n z := by
  let k := stageDegree d (2^n)
  have dn : 0 < d := by
    have := width.zp
    have := o.dp
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) start)
  have tn : 0 ≤ tolerance T.D := by
    have := width.large.log
    unfold tolerance
    positivity
  have entry := h.margins dn o.dp bags (by
    intro x nx nw
    have rep := (le_min_iff.mp (o.rep x nx nw)).1
    linarith only [rep,tn,scale,zn])
  obtain ⟨kp,ev,lg,lo,up,gap,left,F,relative,dis,trim,rest⟩ :=
    width.factors start high size de P A entry
  have tracks (i) : T.Track (F i) k j b T.ε := by
    rw [scale]
    exact h.refine (relative i) tn
  have actual := rate.trans (mul_le_mul_of_nonneg_left lg o.gp.le)
  have laws (i) := (tracks i).law o original (legal.mono (relative i).sub)
    kp actual (fits (ok k lg))
  exact ⟨kp,ev,lg,lo,up,gap,left,F,⟨fun i => (relative i).sub,dis,
    fun i => (laws i).1,fun i => (laws i).2⟩,tracks,trim,rest⟩

end
end MultiTotal.Division.Frame
