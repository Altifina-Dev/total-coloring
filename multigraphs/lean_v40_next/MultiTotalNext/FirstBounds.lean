import MultiTotalNext.FirstAbsorb

/-! Boundary and contact estimates after simultaneous absorption.
For v40 use loss ℓ = 1/n and b = N/n. The new boundary budget is 3b. -/

namespace MultiTotal.Absorption

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (P : Absorption V I)
    {G : Graph V E} {d : ℕ} {N ℓ b : ℝ}

/-- The original number of boundary incidences, divided by the degree squared,
is bounded independently on each shore. -/
def Budget (G : Graph V E) (d : ℕ) (b : ℝ) : Prop :=
  ∀ i, ∑ x ∈ P.part i, ((d : ℝ) - G.edgeTo (P.part (P.paired i)) x) ≤ b * d ^ 2

theorem initial_budget (hl : 0 ≤ ℓ) (size : ∀ i, ((P.part i).card : ℝ) ≤ N * d)
    (degree : ∀ i, ∀ x ∈ P.part i, (1 - ℓ) * d ≤ G.edgeTo (P.part (P.paired i)) x) :
    P.Budget G d (N * ℓ) := by
  intro i
  calc
    _ ≤ ∑ _x ∈ P.part i, ℓ * d := sum_le_sum fun x hx => by linarith only [degree i x hx]
    _ = ((P.part i).card : ℝ) * (ℓ * d) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * d * (ℓ * d) := mul_le_mul_of_nonneg_right (size i) (by positivity)
    _ = _ := by ring

variable [Fintype V] [DecidableRel G.underlying.Adj]

theorem added_size (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b) (i : I) :
    ((P.added G d i).card : ℝ) ≤ 2 * b * d := by
  have hp : (0 : ℝ) < d := by positivity
  apply le_of_mul_le_mul_right _ (half_pos hp)
  calc
    _ = ∑ _x ∈ P.added G d i, (d : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ P.added G d i, G.edgeTo (P.part (P.paired i)) x := by
      exact sum_le_sum fun x hx => (P.dominant hd (mem_filter.mp hx).2).le
    _ = ∑ y ∈ P.part (P.paired i), G.edgeTo (P.added G d i) y := G.sum_edgeTo_comm _ _
    _ ≤ ∑ y ∈ P.part (P.paired i), ((d : ℝ) - G.edgeTo (P.part i) y) := by
      exact sum_le_sum fun y _ =>
        le_sub_iff_add_le'.mpr (G.edgeTo_partition hG (P.old_added G d i i) y)
    _ ≤ b * d ^ 2 := by simpa only [P.back i] using low (P.paired i)
    _ = _ := by ring

theorem enlarged_size (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b) (i : I) :
    ((P.enlarged G d i).card : ℝ) ≤ (P.part i).card + 2 * b * d := by
  rw [enlarged, card_union_of_disjoint (P.old_added G d i i), Nat.cast_add]
  exact add_le_add le_rfl (P.added_size hG hd low i)

theorem boundary_budget (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b) (i : I) :
    ∑ x ∈ P.enlarged G d i, ((d : ℝ) - (G.star (P.retained G d i) x).card) ≤
      3 * b * d ^ 2 := by
  let f (x : V) := (d : ℝ) - (G.star (P.retained G d i) x).card
  have old : ∑ x ∈ P.part i, f x ≤ b * d ^ 2 := by
    refine le_trans (sum_le_sum ?_) (low i)
    intro x hx
    apply sub_le_sub_left
    rw [← P.retained_degree hG hd (P.old_sub G d i hx)]
    exact G.edgeTo_mono (P.old_sub _ _ _) _
  have new : ∑ x ∈ P.added G d i, f x ≤ 2 * b * d ^ 2 := by
    calc
      _ ≤ ∑ _x ∈ P.added G d i, (d : ℝ) :=
        sum_le_sum fun _ _ => sub_le_self _ (Nat.cast_nonneg _)
      _ = ((P.added G d i).card : ℝ) * d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * b * d * d := mul_le_mul_of_nonneg_right (P.added_size hG hd low i) (by positivity)
      _ = _ := by ring
  change ∑ x ∈ P.enlarged G d i, f x ≤ _
  rw [enlarged, sum_union (P.old_added G d i i)]
  linarith only [old, new]

theorem tight_score (hG : G.delta ≤ d) (hd : 0 < d) (low : P.Budget G d b)
    {i : I} (test : P.tested i) (tight : P.tight i) (small : 2 * b ≤ P.threshold i)
    {x : V} (hx : x ∈ P.exterior G d) :
    degreeTo G.underlying (P.enlarged G d i) x ≤ (1 - P.threshold i) * d := by
  have miss : ¬ P.qualifies G d i x := (mem_filter.mp hx).2 i
  simp only [qualifies, score, test, tight, ite_true, true_and, not_le] at miss
  rw [enlarged, degreeTo_union _ (P.old_added G d i i)]
  have add := (degreeTo_le_card G.underlying _ x).trans (P.added_size hG hd low i)
  linarith only [miss, add, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d)]

theorem small_score (hG : G.delta ≤ d) (hd : 0 < d) (hm : G.mu ≤ 2) (low : P.Budget G d b)
    {i : I} (test : P.tested i) (tight : ¬ P.tight i) (small : 4 * b ≤ P.threshold i)
    {x : V} (hx : x ∈ P.exterior G d) :
    G.edgeTo (P.enlarged G d i) x ≤ (1 - P.threshold i) * d := by
  have miss : ¬ P.qualifies G d i x := (mem_filter.mp hx).2 i
  simp only [qualifies, score, test, tight, ite_false, true_and, not_le] at miss
  rw [enlarged, G.edgeTo_union (P.old_added G d i i)]
  have add := (degreeTo_le_card G.underlying _ x).trans (P.added_size hG hd low i)
  have mult := G.edgeTo_le_multiple hm (P.added G d i) x
  norm_num at mult
  linarith only [miss, add, mult, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d)]

omit [Fintype V] in
theorem retained_away (d : ℕ) (i : I) (e : E) (he : e ∈ P.retained G d i) :
    G.a e ∉ P.exterior G d ∧ G.b e ∉ P.exterior G d := by
  rcases (mem_filter.mp he).2 with ⟨a, b⟩ | ⟨a, b⟩ <;>
    exact ⟨disjoint_right.mp (P.exterior_away G d _) a, disjoint_right.mp (P.exterior_away G d _) b⟩

end
end MultiTotal.Absorption
