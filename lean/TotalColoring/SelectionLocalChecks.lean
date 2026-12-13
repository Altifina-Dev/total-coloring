import TotalColoring.SelectionLocalSupport
import TotalColoring.SelectionLocalWaiting

/-!
# Local requirements for one outcome of the selection experiment

The waiting-vertex and open-path events are indexed separately.
A deletion rule specifies which path histories it reads. This gives
the deterministic families read by all requirements before expanding
them by the conflict radius.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C I J : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R : ℕ}

namespace MenuData

/-- Apply the per-vertex selection bound before the loss estimates.
The three loss inputs represent the exceptional paths, core overloads
and forbidden light contacts, respectively. -/
theorem kept_vertex (D : MenuData P V C) (T : D.Parameters R) {B : BitTable P R}
    (hB : (D.toVacancyData T).process.recipe.calibrated B)
    (steps : (D.toVacancyData T).SmallSteps)
    (simple : ∀ p, D.full p ≠ 0 → D.a p ≠ D.b p) (htau : 0 ≤ D.tau)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8)
    (K : P → Run P R → Prop) (sub : (D.toVacancyData T).Retained K)
    (v : V) (hv : v ∈ D.real) {err small core : ℝ} (hc : 0 ≤ core)
    (miss : (∑ i, T.sigma i) * (D.missedAt v).card / D.degree ≤ err)
    (scale : 2 * D.tau + ((D.toVacancyData T).badFactor + 1) * D.tau₁ + core ≤
      T.epsilon / 6) (fine : err + small ≤ T.epsilon / 50)
    (loss : ∑ p ∈ D.graph.incident v,
      B.source.law.prob (fun z => (D.toVacancyData T).schedule.selected R z p ∧ ¬K p z) ≤
        D.tau + 3 * core / 10 + small + T.epsilon / 50) :
    1 - T.epsilon / 3 ≤ ∑ p ∈ D.graph.incident v, B.source.law.prob (K p) := by
  refine le_trans ?_ ((D.toVacancyData T).retained_bound B K sub v
    (D.selected_vertex T hB steps simple htau endtime v hv miss) loss)
  linarith only [hc, scale, fine, T.epsilon_pos]

end MenuData

namespace VacancyData

variable (D : VacancyData P V C R) (K : P → Run P R → Prop)
  (mask : P → Finset P) (A : I → Finset V) (U : J → Finset P) (k : J → ℕ)

/-- For a tested vertex set, read the deletion rules of all incident
paths. For an open-path test, read the path records themselves. -/
def inspected : I ⊕ J → Finset P :=
  Sum.elim (fun i => ((A i).biUnion D.graph.incident).biUnion mask) U

def failure : I ⊕ J → Run P R → Prop :=
  Sum.elim (fun i z => D.epsilon * D.degree ≤ D.waiting K (A i) z)
    (fun j z => k j ≤ D.schedule.openCount (U j) z)

theorem local_checks (rule : ∀ p, D.schedule.Reads R (mask p) (K p)) (i : I ⊕ J) :
    D.schedule.Reads R (D.inspected mask A U i) (D.failure K A U k i) := by
  classical
  intro x y he
  cases i with
  | inl i =>
    have hv (v : V) (h : v ∈ A i) : D.covered K v x ↔ D.covered K v y := by
      apply exists_congr
      intro p
      apply and_congr_right
      intro hp
      apply rule p
      intro q hq
      exact he q (mem_biUnion.mpr ⟨p, mem_biUnion.mpr ⟨v, h, hp⟩, hq⟩)
    have hw : D.waiting K (A i) x = D.waiting K (A i) y := by
      unfold waiting
      exact congrArg Finset.card (filter_congr fun v h => not_congr (hv v h))
    change D.epsilon * D.degree ≤ (D.waiting K (A i) x : ℝ) ↔ _
    rw [hw]
    rfl
  | inr j =>
    have hw : D.schedule.openCount (U j) x = D.schedule.openCount (U j) y := by
      unfold Schedule.openCount
      refine congrArg Finset.card (filter_congr ?_)
      intro p hp
      rw [(he p hp).1]
    change k j ≤ D.schedule.openCount (U j) x ↔ _
    rw [hw]
    rfl

end VacancyData

/-- A sufficient common failure budget at dependency degree d. -/
def localRisk (d : ℕ) : ℝ := 1 / (4 * ((d : ℝ) + 1))

theorem localRisk_bound (d : ℕ) :
    ∃ w : ℝ, 0 ≤ w ∧ w < 1 ∧ localRisk d ≤ w * (1 - w) ^ d := by
  let w := 1 / (2 * ((d : ℝ) + 1))
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w < 1 := by
    unfold w
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨w, hw, hw', ?_⟩
  have hp := failure_product (range d) (fun _ => w) (fun _ => hw) (fun _ => hw'.le)
  rw [sum_const, prod_const, card_range, nsmul_eq_mul] at hp
  have half : (1 / 2 : ℝ) ≤ 1 - d * w := by
    unfold w
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (half.trans hp) hw)
  unfold localRisk w
  exact le_of_eq (by field_simp; norm_num)

end

end TotalColoring.Selection
