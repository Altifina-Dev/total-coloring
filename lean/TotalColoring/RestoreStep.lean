import TotalColoring.RestoreRoom
import TotalColoring.RestoreCrossLimit
import TotalColoring.RestoreScale
import TotalColoring.RestoreDensity
import TotalColoring.RestoreGapScale

/-! A restored stage records the gap of the new graph, the only
places where new edges are possible, the cost paid locally and
the two bounds on artificial edges. -/

namespace TotalColoring.Restore

open Finset Split Round SimpleGraph
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K]
    {d N t r p j : ℕ} {L β γ g : ℝ} {J : Fin r → SimpleGraph V}
    {G D F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel D.Adj]
    [DecidableRel F.Adj] {A : Finset (Finset V)} {Y Z U : K → Finset V}
    {X : V → Finset V}

def dropGap (β : ℝ) (d : ℕ) := β / (12 * (Real.log d) ^ 6)

def allowance (d : ℕ) := (d : ℝ) ^ ((4 : ℝ) / 5)

structure Step (G F : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph (Copies d × V)) [DecidableRel H.Adj] (A : Finset (Finset V))
    (Y Z U : K → Finset V) (X : V → Finset V)
    (J : Fin r → SimpleGraph V) (t N : ℕ) (g β γ : ℝ) : Prop where
  reg : H.IsRegularOfDegree (t-r)
  gap : Gap H (t-r) N (g - dropGap β d)
  within : ∀ i x y, H.Adj (i,x) (i,y) → (G \ selected J).Adj x y ∨
    (¬ F.Adj x y ∧ ∃ k, across (Y k) (Z k) (x,y))
  cost : ∀ i x, (((H.neighborFinset (i,x)).filter fun z =>
    ¬ (i = z.1 ∧ G.Adj x z.2)).card : ℝ) ≤ 5 * err d
  test : ∀ i, ∀ S ∈ A, ((∑ x ∈ S, cross H i x : ℕ) : ℝ) ≤
    S.card * rate d N r γ + err d
  block : ∀ i k, ((∑ x ∈ Y k ∪ Z k, cross H i x : ℕ) : ℝ) ≤
    r * slope (Y k) (Z k) (U k) X N (γ*d/3) + toll (U k) d (γ*d/3)

omit [DecidableRel F.Adj] in
theorem finish_step {R : Finset (V × V)} {H : SimpleGraph (Copies d × V)}
    [DecidableRel H.Adj] (layout : Layout D A Y Z U X d p N γ)
    (pick : Picked G A d N j t r L J)
    (cut : Pruned (G \ selected J) ((G \ selected J) ⊓ D) A (boundary U X)
      (requests J) (t-r) d (rate d N r γ) (γ*d/3) R)
    (done : Filled (remaining (G \ selected J) R) F H Y Z (deficit R) (t-r))
    (pos : 0 < γ*d/3) (one : 1 ≤ err d) (small : rate d N r γ ≤ err d)
    (loss : ∀ S : Finset V, S.card ≤ N →
      2 * edges (G \ selected J) S ≤
        ((1 - (g - dropGap β d)) * ((t-r : ℕ) : ℝ) - 5 * err d) * S.card) :
    Step G F H A Y Z U X J t N g β γ := by
  have cost (Q : SimpleGraph V) [DecidableRel Q.Adj]
      (sub : remaining (G \ selected J) R ≤ Q) (i : Copies d) (x : V) :
      (((H.neighborFinset (i,x)).filter fun z =>
        ¬ (i = z.1 ∧ Q.Adj x z.2)).card : ℝ) ≤ 5 * err d := by
    have le : ((H.neighborFinset (i,x)).filter fun z =>
        ¬ (i = z.1 ∧ Q.Adj x z.2)).card ≤ 2 * deficit R x + 1 := by
      refine le_trans (card_le_card ?_) (done.cost i x)
      intro z hz
      obtain ⟨hit, miss⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hit, fun hz => miss ⟨hz.1, sub hz.2⟩⟩
    have est := Nat.cast_le (α := ℝ) |>.mpr le
    push_cast at est
    linarith only [one, est, cut.single layout.fam small x]
  refine ⟨done.reg, ?_, ?_, cost G (fun _ _ h => h.1.1), ?_, ?_⟩
  · intro S hs
    simpa only [sub_add_cancel] using density (G \ selected J) H loss
      (cost _ (fun _ _ h => h.1)) S hs
  · exact fun i x y h => (done.within i x y h).imp_left And.left
  · intro i S hs
    exact (Nat.cast_le.mpr (sum_le_sum (fun x _ => done.cap i x))).trans (cut.2.2.1 S hs)
  · intro i k
    rw [done.total]
    exact cross_limit layout pick cut pos inf_le_right k

end
end TotalColoring.Restore
