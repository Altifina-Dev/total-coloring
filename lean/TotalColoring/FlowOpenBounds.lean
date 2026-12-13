import TotalColoring.FlowOpenLoads
import TotalColoring.FlowOpenCaps

/-! Collect the three deterministic bounds used by the selection theorem.
Only the opening means depend on the round parameters. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I : Type} [Fintype I] [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R)

structure OpenBounds (U : I → Finset (Trial V C n)) (k : I → ℕ) (M δ : ℝ)
    (u v : ℕ) : Prop where
  loads : ∀ i, (U i ∩ (D.processData h T).active).card ≤ u
  reverseLoads : ∀ p ∈ (D.processData h T).active, (readers univ U p).card ≤ v
  caps : ∀ i, OpenCap d (k i) M δ
    (lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d)

theorem open_bounds [DecidableEq I] {L δ : ℝ} {a : ℕ}
    (part core : I → Finset V) (width : I → ℝ)
    (lp : 1 ≤ L) (rd : Fintype.card C ≤ d) (support : D.RowSupport a)
    (small : ∀ i, ((part i).card : ℝ) ≤ 4002*L*d)
    (large : ∀ i, ((core i).card : ℝ) ≤ 4002*L*d)
    (few : ∀ x, (univ.filter fun i => x ∈ part i).card ≤ 1)
    (pairs : ∀ x, (univ.filter fun i => x ∈ core i).card ≤ 2)
    (away : ∀ i, Disjoint (core i) S)
    (low : ∀ i, 9/10*(d:ℝ) ≤ width i)
    (size : ∀ i, ((core i).card : ℝ) ≤ 2*width i)
    (weight : ∀ i c, ∑ y ∈ core i, ∑ z, D.R c y z ≤ D.t*width i)
    (tp : 0 ≤ D.t) (budget : lambdaBeta T.epsilon T.gamma*D.t ≤ δ/10) :
    D.OpenBounds h T (openPaths part core n) (openCount d δ width)
      (openMean L (lambdaBeta T.epsilon T.gamma) n) δ
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n a)) (2*(2*n+4)+2) := by
  have one : 1 ≤ d := (by decide : 1 ≤ 5).trans h.big
  have enough := Nat.le_ceil (4002*L*(d:ℝ))
  have card : 1 ≤ ⌈4002*L*(d:ℝ)⌉₊ := by
    have le : (d:ℝ) ≤ 4002*L*d := le_mul_of_one_le_left (Nat.cast_nonneg d)
      (by linarith only [lp])
    exact one.trans (Nat.cast_le.mp (le.trans enough))
  refine ⟨?_, fun p _ => open_reverse part core few pairs p, ?_⟩
  · exact D.open_load part core support _ (fun _ hp => D.active_full h T hp) card
      (fun i => Nat.cast_le.mp ((small i).trans enough))
      (fun i => Nat.cast_le.mp ((large i).trans enough))
  · exact D.open_caps part core width lp (by unfold lambdaBeta; positivity)
      one rd small away low size weight tp budget

end
end TotalColoring.Oriented.System
