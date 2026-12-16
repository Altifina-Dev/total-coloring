import MultiDivision.Exterior
import MultiDivision.TargetSize
import MultiTransfer.Exterior

/-! Exterior exclusion in Theorem 5.6(1) for the exact target family
of the extraction. At an unexposed part the weaker non-strict
contact upper bound already suffices. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E Z B C : Type} [DecidableEq C] [DecidableEq B]
    {G : Graph V E} {H : SimpleGraph Z} [DecidableRel H.Adj]
    {d : ℕ} {θ ν : ℝ} {O : Finset Z} {L : Finset (Finset Z)}
    {paint : Z → Option C} {e : Z ↪ V} {A : G.Painting B} {f : ↥O → C ⊕ B}

def reached (H : SimpleGraph Z) [DecidableRel H.Adj] (f : ↥O → C) (S : Finset Z) (i : C) : ℝ :=
  (S.filter fun v => ∃ x : O, f x = i ∧ H.Adj v x.val).card

set_option maxHeartbeats 1000000 in
theorem Extended.small (h : Extended H d θ ν O L paint e A f) (hd : 0 < d)
    {S : Finset Z} (hs : S ∈ L) (i : C ⊕ B)
    (per : ∀ x ∈ O, degreeTo H S x ≤ 0.4 * d) :
    reached H f S i ≤ (0.4 + 2 * ν) * d := by
  have eq : (1:ℝ) - 0.6 = 0.4 := by norm_num
  have a := h.excluded hd hs i (μ := 0.6) (by norm_num) (by rw [eq]; exact per)
  rw [eq] at a
  exact a

end
end MultiTotal.Bits

namespace MultiTotal.Graph.Extraction

open Finset Selection Bits TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)
    (c : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests c)

def Exclusions [DecidableEq C] (ν : ℝ) (f : ↥((Z).exterior G D) → C) : Prop :=
  (∀ S ∈ X.A, ∀ i, reached G.underlying f S i ≤ (1-c.lam+2*ν)*D) ∧
  (∀ l, (Z).tested l → (Z).tight l →
    ∀ i, reached G.underlying f ((Z).enlarged G D l) i ≤ (1-c.lam+2*ν)*D) ∧
  ∀ l, (Z).tested l → (∀ x ∈ ((Z).exterior G D), degreeTo G.underlying ((Z).enlarged G D l) x ≤ 0.4*D) →
    ∀ i, reached G.underlying f ((Z).enlarged G D l) i ≤ (0.4+2*ν)*D

set_option maxHeartbeats 2200000 in
theorem exclusions {B W T : Type} [DecidableEq C] [DecidableEq B]
    {N' : Graph W T} {A : N'.Painting B} {e : V ↪ W} {paint : V → Option C}
    {ν θ : ℝ} (concl : X.Conclusions c θ) (rate : 3 * Selection.rate N n ≤ 100 * σ)
    (f : ↥((Z).exterior G D) → C ⊕ B) (h : Extended G.underlying D θ ν ((Z).exterior G D) ((Z).targets G D X.A) paint e A f) :
    X.Exclusions c ν f := by
  have le : c.lam ≤ 1 := by linarith only [c.high]
  have hc := (X.exterior_contacts c rate).1
  refine ⟨?_,?_,?_⟩
  · intro S hs i
    have mem : S ∈ ((Z).targets G D X.A) := (Z).mem_targets.mpr (Or.inl hs)
    exact h.excluded X.positive mem i le (fun x hx =>
      (concl.1 S hs).2.2.2.2.1 x (disjoint_left.mp (hc.away S mem) hx))
  · intro l test tight i
    exact h.excluded X.positive ((Z).mem_targets.mpr (Or.inr ⟨l,test,rfl⟩)) i le
      (((concl.2.1 l).2.2.1 test tight).2.2)
  · intro l test per i
    exact h.small X.positive ((Z).mem_targets.mpr (Or.inr ⟨l,test,rfl⟩)) i per

end
end MultiTotal.Graph.Extraction
