import MultiEntry.Choice
import MultiEntry.Relative
import MultiFactors.Stage
import MultiFactors.Saved
import MultiComparison.Layout

/-! Reserve the first factor and compare both outputs with the
original graph. Each estimate uses the same split of named edges. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

variable [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

open TotalColoring.Split

variable {d j : ℕ} {u b e t z : ℝ}

theorem split_ready (h : T.Layout Y L η θ) (entry : T.Track A d j b e)
    (dp : 0 < d) (zp : 0 < z) (many : 2*z+e ≤ 3/(32*(T.μ:ℝ)))
    (tiny : 8*θ+e ≤ 1-z) :
    P.Ready A d z := by
  refine (entry.margins dp Y.positive (fun x hx => many.trans (h.saved x hx)) ?_).ready zp
  intro x nx nw
  exact (add_le_add ((div_le_iff₀ (Nat.cast_pos.mpr Y.positive)).mpr (h.rep x nx nw))
    le_rfl).trans tiny

structure FirstSplit (A U : Finset E) (d k j : ℕ) (b e z : ℝ) : Prop where
  near : |(k:ℝ) - 5*z*T.D| ≤ 1
  even : Even k
  other : Even (d-k)
  le : k ≤ d
  low : 4*z*T.D ≤ (k:ℝ)
  high : 10*z*T.D ≤ ((d-k:ℕ):ℝ)
  reserve : P.Good A U d k T.n z
  work : P.Good A (A \ U) d (d-k) T.n z
  reserve_legal : T.Legal U
  work_legal : T.Legal (A \ U)
  reserve_track : T.Track U k j b e
  work_track : T.Track (A \ U) (d-k) j b e

variable [Fintype J] [DecidableEq J]

theorem first_split (h : T.Layout Y L η θ) (entry : T.Track A d j b e)
    (legal : T.Legal A) (scale : Large p j T.D z u)
    (zp : 0 < z) (small : z ≤ 1/20) (large : 4 ≤ z*T.D)
    (cap : (b₀ p z : ℝ) ≤ 4*z*T.D) (low : z*(Real.log T.D)^6 ≤ d)
    (size : (T.n:ℝ) ≤ u*T.D) (start : T.D-1 ≤ d) (high : d ≤ T.D) (even : Even d)
    (many : 2*z+e ≤ 3/(32*(T.μ:ℝ))) (tiny : 8*θ+e ≤ 1-z)
    (tn : 0 ≤ t) (room : 2*Plan.price p j z ≤ t*(4*z*T.D))
    (err_room : 3*err d ≤ t*(4*z*T.D)) :
    ∃ k U, FirstSplit T A U d k j b (e+t) z := by
  have dp := Nat.cast_pos.mp ((mul_pos zp (pow_pos scale.log 6)).trans_le low)
  obtain ⟨k,near,ke,we,le,kl,wl,permit⟩ :=
    Entry.reserve_degree p zp small large cap start even
  have ready := split_ready T h entry dp zp many tiny
  obtain ⟨U,res,work⟩ := scale.splits d d T.n low high size P d k le_rfl le_rfl even permit A ready
  have step {B : Finset E} {s : ℕ} (a : P.Good A B d s T.n z)
      (sl : 4*z*T.D ≤ (s:ℝ)) : T.Track B s j b (e+t) := by
    have positive := scale.pos
    have sp : 0 < s := Nat.cast_pos.mp ((by positivity : 0 < 4*z*T.D).trans_le sl)
    have pay := mul_le_mul_of_nonneg_left sl tn
    exact entry.refine (a.relative zp sp (room.trans pay) (err_room.trans pay)) tn
  refine ⟨k,U,near,ke,we,le,kl,wl,res,work,legal.mono res.sub,legal.mono work.sub,
    step res kl,step work ?_⟩
  linarith only [wl,large]

end
end MultiTotal.Entry
