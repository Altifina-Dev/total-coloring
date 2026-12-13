import TotalColoring.ContactMatrixCost
import TotalColoring.ContactStage
import TotalColoring.RouteCharge

/-! The forced-trial conclusion for contacts on real sites of the
oriented path system. All quantitative hypotheses are deterministic.
In particular, the same data work for every calibrated table. -/

namespace TotalColoring.Selection.VacancyData

open Finset
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R)

structure TailNumbers (τ₁ θ ν A L δ E m h : ℝ) : Prop where
  cost : W.CostNumbers τ₁ A L δ E
  ordered : 2 * θ ≤ W.degree * τ₁
  pos : 0 < ν
  hm : 0 < m
  sum : 8 * L * (Real.log (1 / W.gamma) + 2) ≤ m
  hh : h = Real.log (ν / (16 * m))
  half : 1 / 2 ≤ h
  tiny : 2 * θ ≤ ν / 4
  scale : θ ≤ h * ν / 16
  exp : Real.exp (-(h * ν) / (16 * θ)) / θ ≤ W.epsilon / (200 * W.budgetConstant)

end
end TotalColoring.Selection.VacancyData

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R)

theorem real_tails (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν a L δ E m H : ℝ} (le : t ≤ θ') (pos : 0 ≤ ν) (cut : 0 ≤ t)
    (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (numbers : (D.processData h T).TailNumbers τ₁ θ' ν a L δ E m H) :
    let W := D.processData h T
    let contacts := realContacts S n weight nn t θ' ν le pos
    ∀ table, W.process.recipe.calibrated table → ∀ p,
      contacts.ForcedTail W (fun q y => W.schedule.selected R y q) table p := by
  intro W contacts table cal p
  refine contacts.forced_of_predictable W cal ?_ p
  refine {
    M := fun i => 8 * W.sigma i * L / W.stage i
    m := m
    h := H
    cutoff := cut
    pos := numbers.pos
    mn := fun i => div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (W.inc i).1) numbers.cost.limit) (W.stage_pos i).le
    hm := numbers.hm
    ms := (W.limit_sum _ numbers.cost.limit).trans numbers.sum
    hh := numbers.hh
    half := numbers.half
    tiny := numbers.tiny
    scale := numbers.scale
    exp := numbers.exp
    cost := ?_
  }
  intro q v _ s hs
  have hr := nn s v
  refine ⟨E * weight s v, W.risk_sum numbers.cost hr, ?_⟩
  intro i
  let c := contacts.col q
  let u := clippedSite (n := n) (C := C) weight s (weight s v)
  have eq : contacts.charge c s (contacts.weight s v) = W.realCharge c u :=
    funext (D.real_charge h T weight nn le pos c s (weight s v))
  rw [eq]
  exact W.matrix_cost i c cal numbers.cost ((D.menu h).matrix_entry T c)
    u (clippedSite_nn weight nn _ _) (clippedSite_le weight _ hr) hr
    ((D.clippedSite_sum h T weight nn s _).trans (mass s))
    ((mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0 : ℝ) ≤ 2)).trans numbers.ordered)

end
end TotalColoring.Oriented.System
