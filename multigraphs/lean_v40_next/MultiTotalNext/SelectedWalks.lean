import MultiTotalNext.SelectedCores
import MultiTotalNext.FirstShort

/-! Both walk alternatives of Theorem 5.1 for the later family.
All counts refer to the same retained graphs and their original names. -/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J q : ℕ} {α : ℕ → ℝ} {β γ : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y) (c : Cutoffs N n)

def few (s : P.cores) : Prop :=
  let A := (P.data s).side false
  let B := (P.data s).side true
  ((G.gaps A B).card:ℝ) ≤ (if A = B then 2*c.ρ else c.ρ)*D^2

def tests := P.classify c (P.few c)

theorem low_threshold (s : P.cores) : 2*(P.tests c).threshold s ≤ 1/10000 :=
  (P.threshold c (P.few c) s).2

theorem few_bound {s : P.cores} (h : (P.tests c).test s) :
    ((G.gaps (P.part (P.left s)) (P.part (P.pair (P.left s)))).card:ℝ) ≤ 2*c.ρ*D^2 := by
  rw [P.side_R]
  apply le_trans (show P.few c s from h.1)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have nonneg : 0 ≤ rate N n := by unfold rate; positivity
  split <;> linarith only [c.scale,c.spread,nonneg]

variable [Fintype V]

theorem tested_size (bound : G.delta ≤ D) (dp : 0 < D) {s : P.cores}
    (h : (P.tests c).test s) (p : V → Finset (Fin q)) :
    ((P.core (P.tests c) s p).shape.size:ℝ) ≤ 6/5 * D := by
  have cap (i : P.idx) (hi : i.val.1 = s) :
      (((P.absorb (P.tests c)).enlarged G D i).card:ℝ) ≤ 6/5*D := by
    have old : ((P.part i).card:ℝ) ≤ ((P.data i.val.1).m:ℝ) :=
      Nat.cast_le.mpr ((P.data i.val.1).m_le _)
    rw [hi] at old
    have max : ((P.data s).m:ℝ) ≤ (1+c.ρ)*D := h.2
    have base := (P.absorb (P.tests c)).enlarged_size bound dp (P.budget (P.tests c)) i
    apply base.trans
    change ((P.part i).card:ℝ) + 2*rate N n*D ≤ _
    have w : 1+c.ρ+2*rate N n ≤ 6/5 := by linarith only [c.scale,c.spread,c.width]
    linarith only [old,max,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg D (α := ℝ))]
  change ((shoreShape (P.L (P.tests c) s) (P.R (P.tests c) s)).size:ℝ) ≤ _
  rw [shore_size,Nat.cast_max]
  exact max_le (cap (P.left s) rfl) (cap _ (P.pair_core (P.left s)))

theorem tested_walks (bound : G.delta ≤ D) (large : 100 ≤ D) (mu : G.mu ≤ 2)
    {s : P.cores} (h : (P.tests c).test s) (p : V → Finset (Fin q)) :
    let C := P.core (P.tests c) s p
    ∀ x y : C.vertices, C.shape.admissible x y →
      (1/10:ℝ)*(C.shape.size:ℝ)^2 ≤ C.graph.namedWalkCount 3 x y := by
  intro C x y adm
  have ends := (admissible_shores (P.L (P.tests c) s) (P.R (P.tests c) s) x y).mp adm
  refine (P.absorb (P.tests c)).short_walks C (i := P.left s) rfl rfl bound mu large ?_ ?_ ?_
    (P.tested_size c bound (by omega) h p) x y ends.1 ends.2
  · intro j v hv
    exact (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (show 1/(n:ℝ) ≤ 2/100 by linarith [initial_small c]) _)
      (Nat.cast_nonneg D)).trans (P.initial_degree j v hv)
  · intro j _
    exact (P.low_threshold c j.val.1).trans (by norm_num)
  · exact (P.few_bound c h).trans (mul_le_mul_of_nonneg_right
      (by linarith [c.width] : 2*c.ρ ≤ 2/100) (sq_nonneg _))

/-- A single walk certificate, valid independently of the eventual palette. -/
theorem walks (bound : G.delta ≤ D) (large : 100 ≤ D) (mu : G.mu ≤ 2)
    (s : P.cores) (p : V → Finset (Fin q)) :
    let C := P.core (P.tests c) s p
    let j := (P.data s).j
    let L := (P.data s).L
    ((P.tests c).test s ∧ ∀ x y : C.vertices, C.shape.admissible x y →
      (1/10:ℝ)*(C.shape.size:ℝ)^2 ≤ C.graph.namedWalkCount 3 x y) ∨
    (¬(P.tests c).test s ∧ 3 ≤ L ∧ L ≤ j ∧ j ≤ J ∧ Odd L ∧
      ∀ x y : C.vertices, C.shape.admissible x y →
      (C.shape.size:ℝ)^(L-1)/j ≤ C.graph.namedWalkCount L x y) := by
  by_cases h : (P.tests c).test s
  · exact Or.inl ⟨h,P.tested_walks c bound large mu h p⟩
  · obtain ⟨low,high,odd⟩ := (P.data s).typed.length
    exact Or.inr ⟨h,low,high,(P.data s).index,odd,P.type_walks (P.tests c) s h p⟩

end
end MultiTotal.Graph.Selection
