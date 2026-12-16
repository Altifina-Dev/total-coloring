import MultiHolder.Tail
import MultiHolder.Menu

/-! Claim 10.3, both unconditionally and conditional on any one
successful trial. The trial need not be at the part or color under
test. The real-end conversion follows v66 RouteCharge. -/

namespace TotalColoring.Selection.BitTable

variable {P : Type} [Fintype P] [DecidableEq P] {R : ℕ}

theorem conditional_force (B : BitTable P R) (p : P) (i : Fin R)
    (E : Run P R → Prop) (hi : 0 < B.source.law.prob (fun x => (x p).1 i = true)) :
    B.source.law.prob (fun x => (x p).1 i = true ∧ E x) /
      B.source.law.prob (fun x => (x p).1 i = true) = (B.force p i).source.law.prob E := by
  have eq : B.source.law.prob (fun x => (x p).1 i = true) = B.rate p i := by
    simpa only [and_true, Law.prob_true, mul_one] using B.force_event p i (fun _ => True)
  rw [div_eq_iff hi.ne', B.force_event, eq, mul_comm]

end TotalColoring.Selection.BitTable

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C P : Type} {n : ℕ} [DecidableEq V] [DecidableEq C]

variable {Z : Type} [Fintype Z] [Fintype V] [Fintype C]
    {S : Finset V} {d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R)

abbrev multiProcess := (D.multiMenu h).toVacancyData T

theorem multi_clip_sum (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    (s : P) (r : ℝ) :
    ∑ x ∈ (D.multiProcess h T).real, clippedSite weight s r x ≤ ∑ v ∈ S, weight s v := by
  change ∑ x ∈ S.map (embed V C (Route V n)), clippedSite weight s r x ≤ _
  rw [sum_map]
  apply sum_le_sum
  intro v _
  change (if weight s v ≤ r then weight s v else 0) ≤ weight s v
  split
  · exact le_rfl
  · exact nn s v

theorem multi_charge (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν : ℝ} (le : t ≤ θ') (pos : 0 ≤ ν) (c : C) (s : P) (r : ℝ) (p : Trial V C n) :
    let W := D.multiProcess h T
    (realContacts S n weight nn t θ' ν le pos).charge c s r p =
      if W.graph.colour p = c then
        ∑ x ∈ W.graph.ends p ∩ W.real, clippedSite weight s r x
      else 0 := by
  change (if p.1 = c then ∑ v ∈ ({p.2.1, p.2.2.1} : Finset V) ∩ S,
      if weight s v ≤ r then weight s v else 0 else 0) =
    (if p.1 = c then ∑ x ∈ ({first p, last S p} : Finset (Site V C n)) ∩
      S.map (embed V C (Route V n)), clippedSite weight s r x else 0)
  rw [← real_ends_map S p, sum_map]
  rfl


set_option maxHeartbeats 1800000 in
theorem claim_10_3 (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν a L δ E m H : ℝ} (cut : t ≤ θ') (pos : 0 ≤ ν)
    (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (numbers : (D.multiProcess h T).TailNumbers τ₁ θ' ν a L δ E m H)
    (table : BitTable (Trial V C n) R)
    (cal : (D.multiProcess h T).process.recipe.calibrated table)
    (c : C) (s : P) (r : ℝ) (hr : 0 < r) (le : r ≤ θ') :
    let W := D.multiProcess h T
    let contacts := realContacts S n weight nn t θ' ν cut pos
    let event := fun x => ν / 2 < contacts.load (fun q y => W.schedule.selected R y q) c s r x
    let target := W.epsilon * r / (100 * W.budgetConstant)
    table.source.law.prob event ≤ target ∧
    (∀ p i, (table.force p i).source.law.prob event ≤ target) ∧
    ∀ p i, 0 < table.source.law.prob (fun x => (x p).1 i = true) →
      table.source.law.prob (fun x => (x p).1 i = true ∧ event x) /
        table.source.law.prob (fun x => (x p).1 i = true) ≤ target := by
  intro W contacts event target
  let u := clippedSite (n := n) (C := C) weight s r
  have eq : contacts.charge c s r = W.realCharge c u :=
    funext (D.multi_charge h T weight nn cut pos c s r)
  have he : event = W.overload c u ν := by
    unfold event ContactData.load
    rw [eq]
    rfl
  have result := W.light_tail cal numbers c ((D.multiMenu h).matrix_entry T c)
    u (clippedSite_nn weight nn _ _) (clippedSite_le weight _ hr.le)
    ((D.multi_clip_sum h T weight nn s r).trans (mass s)) hr le
  rw [he]
  refine ⟨result.1,result.2,?_⟩
  intro p i hi
  rw [table.conditional_force p i _ hi]
  exact result.2 p i

end
end TotalColoring.Oriented.System
