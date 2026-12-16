import MultiSelected.Counts
import TotalColoring.FlowOpenBounds

/-! The three opening tests of Section 10. A nonempty terminal core can
have width only 0.49 times the degree. Doubling its width and halving
the tolerance gives exactly the desired integer threshold. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I : Type} [Fintype I] [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R)

structure MultiOpenBounds (U : I → Finset (Trial V C n)) (k : I → ℕ) (M δ : ℝ)
    (u v : ℕ) : Prop where
  loads : ∀ i, (U i ∩ (D.multiProcess h T).active).card ≤ u
  reverseLoads : ∀ p ∈ (D.multiProcess h T).active, (readers univ U p).card ≤ v
  caps : ∀ i, OpenCap d (k i) M δ
    (lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d)

variable [DecidableEq I] {L δ : ℝ} {a : ℕ}

theorem multi_open_bounds (part core : I → Finset V) (width : I → ℝ)
    (lp : 1 ≤ L) (rd : Fintype.card C ≤ d) (support : D.RowSupport a)
    (small : ∀ i, ((part i).card : ℝ) ≤ 4002*L*d)
    (large : ∀ i, ((core i).card : ℝ) ≤ 4002*L*d)
    (few : ∀ x, (univ.filter fun i => x ∈ part i).card ≤ 1)
    (pairs : ∀ x, (univ.filter fun i => x ∈ core i).card ≤ 2)
    (away : ∀ i, Disjoint (core i) S)
    (low : ∀ i, 0.49*(d:ℝ) ≤ width i)
    (size : ∀ i, ((core i).card : ℝ) ≤ 2*width i)
    (weight : ∀ i c, ∑ y ∈ core i, ∑ z, D.R c y z ≤ D.t*width i)
    (tp : 0 ≤ D.t) (budget : lambdaBeta T.epsilon T.gamma*D.t ≤ δ/20) :
    D.MultiOpenBounds h T (openPaths part core n) (openCount d δ width)
      (openMean L (lambdaBeta T.epsilon T.gamma) n) (δ/2)
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n a)) (2*(2*n+4)+2) := by
  have one : 1 ≤ d := (by decide : 1 ≤ 5).trans h.big
  have enough := Nat.le_ceil (4002*L*(d:ℝ))
  have card : 1 ≤ ⌈4002*L*(d:ℝ)⌉₊ := by
    have le : (d:ℝ) ≤ 4002*L*d := le_mul_of_one_le_left (Nat.cast_nonneg d)
      (by linarith only [lp])
    exact one.trans (Nat.cast_le.mp (le.trans enough))
  refine ⟨?_, fun p _ => open_reverse part core few pairs p, ?_⟩
  · exact D.open_load part core support _ (fun _ hp => D.multi_active_full h T hp) card
      (fun i => Nat.cast_le.mp ((small i).trans enough))
      (fun i => Nat.cast_le.mp ((large i).trans enough))
  · have eq (i : OpenIndex V C I) :
        openCount d (δ/2) (fun j => 2*width j) i = openCount d δ width i := by
      rcases i with x | (p | i)
      · rfl
      · rfl
      rw [openCount, openCount, show 4*(δ/2)*(2*width i) = 4*δ*width i by ring]
    have dn := Nat.cast_nonneg (α := ℝ) d
    have inc (i) : width i ≤ 2*width i := by linarith only [low i,dn]
    intro i
    rw [← eq i]
    exact D.open_caps part core (fun j => 2*width j) lp (by unfold lambdaBeta; positivity)
      one rd small away (fun j => by linarith only [low j,dn])
      (fun j => (size j).trans (mul_le_mul_of_nonneg_left (inc j) (by norm_num)))
      (fun j c => (weight j c).trans (mul_le_mul_of_nonneg_left (inc j) tp)) tp
      (by linarith only [budget]) i

/-- An empty terminal test has no incidences. Use the degree as its
nominal width without changing any of the nonempty tests. -/
theorem multi_open_bounds' (part core : I → Finset V) (width : I → ℝ)
    (lp : 1 ≤ L) (rd : Fintype.card C ≤ d) (support : D.RowSupport a)
    (small : ∀ i, ((part i).card : ℝ) ≤ 4002*L*d)
    (large : ∀ i, ((core i).card : ℝ) ≤ 4002*L*d)
    (few : ∀ x, (univ.filter fun i => x ∈ part i).card ≤ 1)
    (pairs : ∀ x, (univ.filter fun i => x ∈ core i).card ≤ 2)
    (away : ∀ i, Disjoint (core i) S)
    (low : ∀ i, (core i).Nonempty → 0.49*(d:ℝ) ≤ width i)
    (size : ∀ i, ((core i).card : ℝ) ≤ 2*width i)
    (weight : ∀ i c, ∑ y ∈ core i, ∑ z, D.R c y z ≤ D.t*width i)
    (tp : 0 ≤ D.t) (budget : lambdaBeta T.epsilon T.gamma*D.t ≤ δ/20) :
    D.MultiOpenBounds h T (openPaths part core n)
      (openCount d δ (fun i => if (core i).Nonempty then width i else d))
      (openMean L (lambdaBeta T.epsilon T.gamma) n) (δ/2)
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n a)) (2*(2*n+4)+2) := by
  refine D.multi_open_bounds h T part core _ lp rd support small large few pairs away ?_ ?_ ?_
    tp budget
  · intro i
    split
    · exact low i ‹_›
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)
  · intro i
    split
    · exact size i
    · rename_i he
      rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
      positivity
  · intro i c
    split
    · exact weight i c
    · rename_i he
      rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
      exact mul_nonneg tp (Nat.cast_nonneg _)

end
end TotalColoring.Oriented.System
