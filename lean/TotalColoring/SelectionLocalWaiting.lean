import TotalColoring.SelectionLocalOpen

/-!
# Waiting vertices after deletion

The surviving path events at one real vertex are mutually exclusive.
A lower bound on their total probability gives a mean bound on the
number of covered vertices. A supplied even moment estimate then
bounds the probability that too many vertices are still waiting.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C Ω : Type*}

theorem Law.lower_moment (μ : Law Ω) (X : Ω → ℝ) (k : ℕ) {t err : ℝ} (ht : 0 < t)
    (bound : μ.avg (fun x => |X x - μ.avg X| ^ (2 * k)) ≤ err * t ^ (2 * k)) :
    μ.prob (fun x => X x ≤ μ.avg X - t) ≤ err := by
  apply le_of_mul_le_mul_right _ (pow_pos ht (2 * k))
  refine le_trans ?_ bound
  unfold prob
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg x hx)
    apply pow_le_pow_left₀ ht.le
    linarith only [h, neg_le_abs (X x - μ.avg X)]
  · rw [zero_mul]
    exact mul_nonneg (μ.nonneg x hx) (pow_nonneg (abs_nonneg _) _)

namespace VacancyData

variable [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C] [Fintype C]
  {R : ℕ} (D : VacancyData P V C R) (B : BitTable P R) (K : P → Run P R → Prop)

/-- The retained paths may undergo any deletion rule. -/
def Retained : Prop := ∀ p x, K p x → D.schedule.selected R x p

def covered (v : V) (x : Run P R) : Prop := ∃ p ∈ D.graph.incident v, K p x

open scoped Classical in
def waiting (A : Finset V) (x : Run P R) :=
  (A.filter (fun v => ¬D.covered K v x)).card

open scoped Classical in
def score (A : Finset V) (x : Run P R) :=
  (∑ v ∈ A, if D.covered K v x then (1 : ℝ) else 0) / D.degree

theorem covered_bound (sub : D.Retained K) (v : V) (hv : v ∈ D.real) :
    ∑ p ∈ D.graph.incident v, B.source.law.prob (K p) ≤
      B.source.law.prob (D.covered K v) := by
  refine B.source.law.pack _ _ _ (fun p hp _ h => ⟨p, hp, h⟩) ?_
  intro p hp q hq x hk hl
  by_contra hne
  have ht : q ∈ D.process.tests.tested p :=
    (D.graph.mem_tested D.real).mpr
      ⟨v, (mem_filter.mp hp).2, hv, Or.inl (mem_filter.mp hq).2⟩
  exact D.process.tests.no_conflicts R R x p q hne ht ⟨sub p x hk, sub q x hl⟩

/-- Count a deleted selection once, irrespective of how many deletion
rules apply to that path. -/
theorem retained_bound (sub : D.Retained K) (v : V) {a b : ℝ}
    (initial : a ≤ ∑ p ∈ D.graph.incident v, D.selectedRate B p)
    (loss : ∑ p ∈ D.graph.incident v,
      B.source.law.prob (fun z => D.schedule.selected R z p ∧ ¬K p z) ≤ b) :
    a - b ≤ ∑ p ∈ D.graph.incident v, B.source.law.prob (K p) := by
  refine le_trans (sub_le_sub initial loss) ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  have h := B.source.law.prob_close (fun z => D.schedule.selected R z p) (K p)
    (fun z => D.schedule.selected R z p ∧ ¬K p z) (fun z h =>
      ⟨fun hs => of_not_not fun hn => h ⟨hs, hn⟩, sub p z⟩)
  unfold selectedRate
  linarith only [(le_abs_self _).trans h]

theorem score_eq (A : Finset V) (x : Run P R) :
    D.score K A x = ((A.card : ℝ) - D.waiting K A x) / D.degree := by
  classical
  unfold score waiting
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h : ((A.filter (fun v => D.covered K v x)).card : ℝ) +
      (A.filter (fun v => ¬D.covered K v x)).card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun v => D.covered K v x)
  rw [eq_sub_of_add_eq h]

theorem score_avg (A : Finset V) :
    B.source.law.avg (D.score K A) =
      (∑ v ∈ A, B.source.law.prob (D.covered K v)) / D.degree := by
  classical
  unfold Law.avg score Law.prob
  simp only [← mul_div_assoc, ← sum_div_const, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]

theorem score_lower (sub : D.Retained K) (A : Finset V) (real : A ⊆ D.real)
    (keep : ∀ v ∈ A, 1 - D.epsilon / 3 ≤
      ∑ p ∈ D.graph.incident v, B.source.law.prob (K p)) :
    (1 - D.epsilon / 3) * A.card / D.degree ≤ B.source.law.avg (D.score K A) := by
  rw [D.score_avg]
  apply div_le_div_of_nonneg_right _ D.positive.le
  calc
    _ = ∑ _v ∈ A, (1 - D.epsilon / 3) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun v hv => (keep v hv).trans (D.covered_bound B K sub v (real hv))

theorem waiting_tail (sub : D.Retained K) (A : Finset V) (real : A ⊆ D.real)
    (size : (A.card : ℝ) ≤ D.degree)
    (keep : ∀ v ∈ A, 1 - D.epsilon / 3 ≤
      ∑ p ∈ D.graph.incident v, B.source.law.prob (K p))
    (k : ℕ) {t err : ℝ} (ht : 0 < t) (small : t ≤ 2 * D.epsilon / 3)
    (moment : B.source.law.avg (fun x =>
      |D.score K A x - B.source.law.avg (D.score K A)| ^ (2 * k)) ≤ err * t ^ (2 * k)) :
    B.source.law.prob (fun x => D.epsilon * D.degree ≤ D.waiting K A x) ≤ err := by
  refine le_trans (B.source.law.prob_mono ?_) (B.source.law.lower_moment _ k ht moment)
  intro x hx
  rw [D.score_eq]
  refine le_trans ?_ (sub_le_sub (D.score_lower B K sub A real keep) (le_refl t))
  rw [div_le_iff₀ D.positive, sub_mul, div_mul_cancel₀ _ D.positive.ne']
  linarith only [hx, mul_le_mul_of_nonneg_right small D.positive.le,
    mul_le_mul_of_nonneg_left size D.epsilon_pos.le]

end VacancyData

end

end TotalColoring.Selection
