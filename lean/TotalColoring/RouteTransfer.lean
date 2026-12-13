import TotalColoring.MaskMoments

/-! Path exclusions imposed by transfers fixed before the path
experiment. The rejection cost uses the selected rate, which is
smaller than the opening bound used for collisions. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n R : ℕ} {T τ b : ℝ} {D : System C S n T τ}

/-- Prohibited exterior ends, vertices touched in each color and
actual edges inserted in any color by the earlier transfers. -/
structure Transfers (V C : Type) where
  ends : C → Finset V
  used : C → Finset V
  inserted : Finset (V × V)

namespace Transfers

variable (H : Transfers V C) (F : D.Zones b)
    (W : VacancyData (Trial V C n) (Site V C n) C R)

def safe (q : Trial V C n) :=
  q.2.1 ∉ H.ends q.1 ∧ q.2.2.1 ∉ H.ends q.1 ∧ Disjoint (visits q) (H.used q.1) ∧
  ∀ e ∈ H.inserted, ∀ i, ¬StoppedWalk.sameEdge e.1 e.2 (q.2.2.2.2 i).1 (q.2.2.2.2 i).2

def clean (q : Trial V C n) (x : Run (Trial V C n) R) := F.kept W q x ∧ H.safe q

theorem final_rule : W.FinalRule (H.clean F W) F.inspect := by
  intro p x y agree
  exact and_congr (F.final_rule W p x y agree) Iff.rfl

theorem loss {B : BitTable (Trial V C n) R} (hB : W.process.recipe.calibrated B)
    (dom : ∀ q, W.weight q ≤ full S D.weights q)
    (U : Finset (Trial V C n)) {z t : ℝ} (pos : 0 ≤ D.interaction + b)
    (all : ∑ p ∈ U, full S D.weights p ≤ z)
    (transfer : ∑ p ∈ U.filter (fun p => ¬H.safe p), W.weight p ≤ t) :
    ∑ p ∈ U, B.source.law.prob (fun x => W.schedule.selected R x p ∧ ¬H.clean F W p x) ≤
      W.budgetConstant / W.degree * z * (W.budgetConstant / W.degree * (D.interaction + b)) +
        (∑ i, W.sigma i) / W.degree * t := by
  let L := B.source.law
  let fail (p : Trial V C n) := L.prob (fun x => W.schedule.selected R x p ∧ ¬F.kept W p x)
  let a := (∑ i, W.sigma i) / W.degree
  have ha : 0 ≤ a := div_nonneg (sum_nonneg fun i _ => (W.inc i).1) W.positive.le
  have point (p : Trial V C n) : L.prob
      (fun x => W.schedule.selected R x p ∧ ¬H.clean F W p x) ≤
      fail p + (if ¬H.safe p then a * W.weight p else 0) := by
    by_cases h : H.safe p
    · simp [clean, h, fail]
    · have nn : 0 ≤ fail p := L.prob_nonneg _
      rw [ite_eq_left h]
      exact (L.prob_mono (fun _ hx => hx.1)).trans
        ((W.selected_upper hB p).trans (le_add_of_nonneg_left nn))
  refine (sum_le_sum (fun p _ => point p)).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← mul_sum]
  exact add_le_add (F.calibrated_loss W B hB dom U pos all)
    (mul_le_mul_of_nonneg_left transfer ha)

end Transfers
end
end TotalColoring.Oriented.System
