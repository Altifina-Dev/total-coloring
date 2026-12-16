import MultiComparison.Initial
import MultiComparison.Scale
import MultiFactors.Theorem

/-! Initial and temporary matchings for the fixed-multiplicity
extraction. The same threshold works before and after the reserve
is chosen and across all copies. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] (H : Graph U B)

variable {T H} {c : C} {I : Finset J} {X : Finset V}
    [Fintype B] [DecidableRel H.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    [Fintype E] [Fintype J] {j : ℕ} {b η : ℝ}
    {Y : H.Extraction T.D n N m α r a β γ} {L : Y.later.Tests}


open TotalColoring.Round TotalColoring.Split

variable [Fintype C] [DecidableEq C] {θ z : ℝ} {u l : ℕ}
    {M : Finset (Finset V)} {W R : Finset (Finset E)}

theorem Layout.preliminary (h : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (q : StageScale p u T.μ N j T.D l T.g b η θ z β)
    (degree : H.delta = T.D) (reg : ∀ x, H.deg x = T.D) (odd : H.OddCuts)
    (tests : T.Tests u N M W R) :
    ∃ B ⊆ T.A, G.Matching B ∧ ∀ S ∈ M, S ⊆ P.X ∪ P.W →
      losses (G.view B) S ≤ (S.card:ℝ)/T.n + 17*err T.D := by
  obtain ⟨bound,ok⟩ := q.ok T rfl rfl rfl v
  obtain ⟨o,original⟩ := h.inputs v s bound degree reg odd
  exact o.preliminary original h.legal
    (bound.rate.trans (mul_le_mul_of_nonneg_left bound.start s.gp.le))
    (ok T.D bound.start) q.pick tests

variable [DecidableEq J] {A : Finset E}

theorem Layout.stage (h : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (q : StageScale p u T.μ N j T.D l T.g b η θ z β)
    (degree : H.delta = T.D) (reg : ∀ x, H.deg x = T.D) (odd : H.OddCuts)
    (legal : T.Legal A) (entry : T.Track A d j b (tolerance T.D))
    (start : 10*z*T.D ≤ (d:ℝ)) (high : d ≤ T.D) (de : Even d)
    (tests : T.Tests u N M W R) :
    let k := stageDegree d (2^l)
    0 < k ∧ Even k ∧ (Real.log T.D)^5 ≤ k ∧ 6*z*stageCount T.D ≤ (k:ℝ) ∧
      k ≤ 2*stageCount T.D ∧ 2^l*k + 2*(2^l) ≤ d ∧ d < 2^l*k + 4*(2^l) ∧
      ∃ F : Fin (2^l) → Finset E, T.Supply A F k ∧
        (∀ i, T.Track (F i) k j b T.ε) ∧
        P.Good A (univ.biUnion F) d (2^l*k) T.n z ∧
        P.Good A (A \ univ.biUnion F) d (d-2^l*k) T.n z ∧
        Nonempty (T.Selection F k N M W R) ∧
        ∀ r ≤ 2^l, ∃ f : Fin r ↪ Fin (2^l), Nonempty (T.Selection (F ∘ f) k N M W R) := by
  obtain ⟨bound,ok⟩ := q.ok T rfl rfl rfl v
  obtain ⟨o,original⟩ := h.inputs v s bound degree reg odd
  have size : (T.n:ℝ) ≤ N*(T.D:ℝ) := by rw [v.size,Nat.cast_mul]
  exact entry.stage o original legal q.width start high size de v.scale s.zn
    (fun x hx => bound.trim.trans (h.saved x hx)) bound.rate ok q.pick tests

end
end MultiTotal.Division.Frame
