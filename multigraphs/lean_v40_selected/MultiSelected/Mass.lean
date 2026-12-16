import MultiHolder.Light
import TotalColoring.RouteChargeMass

/-! The budget for the actual charges uses the multigraph menu.
The row argument follows RouteChargeMass in v66. Claim 10.3 at
the contact weight gives the required forced event directly. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C P Z : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R)

theorem multi_real_charge_mass (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν : ℝ} (le : t ≤ θ') (pos : 0 ≤ ν) (c : C) (s : P) (r : ℝ) :
    (∑ p, (realContacts S n weight nn t θ' ν le pos).charge c s r p *
      (D.multiProcess h T).weight p) ≤ ∑ v ∈ S, weight s v := by
  let W := D.multiProcess h T
  let E : ContactData (Trial V C n) V C P := realContacts S n weight nn t θ' ν le pos
  let u : Site V C n → ℝ := clippedSite weight s r
  have term (p : Trial V C n) :
      E.charge c s r p * W.weight p =
        ∑ x ∈ W.real, if p ∈ W.graph.row x c then u x * W.weight p else 0 := by
    have eq : E.charge c s r p = if W.graph.colour p = c then
        ∑ x ∈ W.graph.ends p ∩ W.real, u x else 0 :=
      D.multi_charge h T weight nn le pos c s r p
    rw [eq, ← sum_filter]
    by_cases hc : W.graph.colour p = c
    · have row : W.real.filter (fun x => p ∈ W.graph.row x c) = W.graph.ends p ∩ W.real := by
        ext x
        simp only [mem_filter, Incidence.row, Incidence.incident, Incidence.family,
          mem_inter, mem_univ, hc, true_and, and_true]
        exact and_comm
      rw [ite_eq_left hc, row, sum_mul]
    · have row : W.real.filter (fun x => p ∈ W.graph.row x c) = ∅ := by
        ext x
        simp [Incidence.row, Incidence.family, hc]
      rw [ite_eq_right hc, row, sum_empty, zero_mul]
  refine le_trans ?_ (D.multi_clip_sum h T weight nn s r)
  change (∑ p, E.charge c s r p * W.weight p) ≤ ∑ x ∈ W.real, u x
  simp_rw [term]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
  exact mul_le_of_le_one_right (clippedSite_nn weight nn s r x) (W.rows x c)

theorem multi_real_mask_mass (F : D.Zones b) (p : Trial V C n) :
    (∑ q ∈ F.inspect p, (D.multiProcess h T).weight q) ≤
      1 + (D.interaction + b * F.cap p) :=
  F.inspection_mass (D.multiProcess h T) (fun q => ((D.multiMenu h).weight_bound q).2) p

/-- A common bound for the base masks in the contact budget. -/
theorem multi_real_mask_uniform (F : D.Zones b) (p : Trial V C n) :
    (∑ q ∈ F.inspect p, (D.multiProcess h T).weight q) ≤
      1 + (D.interaction + max b 0 * (univ.sup F.k : ℕ)) := by
  have cap : F.cap p ≤ univ.sup F.k := le_sup (f := F.k) (mem_univ p.2.2.1)
  exact (D.multi_real_mask_mass h T F p).trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul (le_max_left _ _) (Nat.cast_le.mpr cap) (by positivity) (le_max_right _ _))))


theorem multi_real_tails (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν a L δ E m H : ℝ} (le : t ≤ θ') (pos : 0 ≤ ν) (cut : 0 < t)
    (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (numbers : (D.multiProcess h T).TailNumbers τ₁ θ' ν a L δ E m H) :
    let W := D.multiProcess h T
    let contacts := realContacts S n weight nn t θ' ν le pos
    ∀ table, W.process.recipe.calibrated table → ∀ p,
      contacts.ForcedTail W (fun q y => W.schedule.selected R y q) table p := by
  intro W contacts table cal p i v _ s hs
  have pos' : 0 < weight s v := cut.trans hs.1
  exact (D.claim_10_3 h T weight nn le pos mass numbers table cal (contacts.col p) s
    (weight s v) pos' hs.2).2.1 p i

end
end TotalColoring.Oriented.System
