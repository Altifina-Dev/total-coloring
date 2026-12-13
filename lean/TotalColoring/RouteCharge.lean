import TotalColoring.RouteJoint

/-! Transport the contact weight of a real endpoint to the site space.
The endpoint identity uses sets, so it remains valid on trial identifiers
with repeated ends or zero path weight. Private leaves carry no charge. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C P : Type} {n : ℕ}

def clippedSite (weight : P → V → ℝ) (s : P) (r : ℝ) : Site V C n → ℝ :=
  Sum.elim (fun v => if weight s v ≤ r then weight s v else 0) (fun _ => 0)

theorem clippedSite_nn (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    (s : P) (r : ℝ) (x : Site V C n) : 0 ≤ clippedSite weight s r x := by
  rcases x with v | p
  · change 0 ≤ if weight s v ≤ r then weight s v else 0
    split
    · exact nn s v
    · exact le_rfl
  · exact le_rfl

theorem clippedSite_le (weight : P → V → ℝ) (s : P) {r : ℝ} (hr : 0 ≤ r)
    (x : Site V C n) : clippedSite weight s r x ≤ r := by
  rcases x with v | p
  · change (if weight s v ≤ r then weight s v else 0) ≤ r
    split <;> assumption
  · exact hr

variable [DecidableEq V] [DecidableEq C]

theorem real_ends_map (S : Finset V) (p : Trial V C n) :
    (({p.2.1, p.2.2.1} : Finset V) ∩ S).map (embed V C (Route V n)) =
      {first p, last S p} ∩ S.map (embed V C (Route V n)) := by
  let e := embed V C (Route V n)
  have test (v : V) (hv : v ∈ S) :
      e v ∈ ({first p, last S p} : Finset (Site V C n)) ↔
        v ∈ ({p.2.1, p.2.2.1} : Finset V) := by
    rw [show e v = Sum.inl v from rfl]
    by_cases h : p.2.2.1 ∈ S
    · simp [first, last, h]
    · have ne : v ≠ p.2.2.1 := fun eq => h (eq ▸ hv)
      simp [first, last, h, ne]
  ext x
  rw [mem_map, mem_inter, mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨endpt, inside⟩ := mem_inter.mp hv
    exact ⟨(test v inside).mpr endpt, v, inside, rfl⟩
  · rintro ⟨endpt, v, inside, rfl⟩
    exact ⟨v, mem_inter.mpr ⟨(test v inside).mp endpt, inside⟩, rfl⟩

variable {Z : Type} [Fintype Z] [Fintype V] [Fintype C]
    {S : Finset V} {d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R)

theorem clippedSite_sum (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    (s : P) (r : ℝ) :
    ∑ x ∈ (D.processData h T).real, clippedSite weight s r x ≤ ∑ v ∈ S, weight s v := by
  change ∑ x ∈ S.map (embed V C (Route V n)), clippedSite weight s r x ≤ _
  rw [sum_map]
  apply sum_le_sum
  intro v _
  change (if weight s v ≤ r then weight s v else 0) ≤ weight s v
  split
  · exact le_rfl
  · exact nn s v

theorem real_charge (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν : ℝ} (le : t ≤ θ') (pos : 0 ≤ ν) (c : C) (s : P) (r : ℝ) (p : Trial V C n) :
    let W := D.processData h T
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

end
end TotalColoring.Oriented.System
