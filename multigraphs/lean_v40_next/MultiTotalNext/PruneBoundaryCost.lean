import MultiTotalNext.ProtectCharges
import MultiTotalNext.FirstLinks

/-! Replacement means in Lemma 7.6, Step 2. A tested endpoint lies
outside H. The simple incidence estimate below therefore charges
exactly the far endpoint of each available name that reaches the test,
including each parallel edge separately. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {H L T : Finset V} {d : ℕ} {z η : ℝ} {v : V}
    (R F : Finset E) (f : V → ℕ) (touch : Finset ↥H)

theorem available_target_bound (dis : Disjoint H L) (sub : T ⊆ L) (x : ↥H) :
    (∑ y, (if y ∈ T then (1 : ℝ) else 0) *
      (G.star (available G R F H L x) y).card) ≤ G.edgeTo T x.val := by
  let w (y : V) := if y ∈ T then (1 : ℝ) else 0
  have far : x.val ∉ T := fun h => disjoint_left.mp dis x.property (sub h)
  have row (e : E) (he : e ∈ available G R F H L x) :
      ends G w e = if G.other x.val e ∈ T then 1 else 0 := by
    have inc := (G.mem_star.mp (mem_filter.mp he).1).2
    have ne := G.ne e
    unfold ends w Graph.other
    split <;> grind [Graph.Inc]
  rw [← endpoints, G.edgeTo_star]
  calc
    _ = ∑ e ∈ available G R F H L x, if G.other x.val e ∈ T then (1 : ℝ) else 0 :=
      sum_congr rfl row
    _ = (((available G R F H L x).filter (fun e => G.other x.val e ∈ T)).card : ℝ) := by
      rw [← sum_filter]
      simp
    _ ≤ _ := by
      apply Nat.cast_le.mpr
      apply card_le_card
      apply filter_subset_filter
      exact fun _ he => G.mem_star.mpr ⟨mem_univ _, (G.mem_star.mp (mem_filter.mp he).1).2⟩

theorem replacement_cost (dis : Disjoint H L) (sub : T ⊆ L)
    (dp : 0 < d) (zp : 0 < z) :
    (∑ i ∈ touch, (f i.val : ℝ) / (z * d / 8) *
      ∑ y, (if y ∈ T then (1 : ℝ) else 0) * (G.star (available G R F H L i) y).card) ≤
      8 / z * ∑ x ∈ H, G.edgeTo T x / d * f x := by
  have pos : (0 : ℝ) < d := by positivity
  let cost (x : V) := G.edgeTo T x / d * f x
  have small : touch.image Subtype.val ⊆ H := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact i.property
  have total : ∑ i ∈ touch, cost i.val ≤ ∑ x ∈ H, cost x := by
    rw [← sum_image (s := touch) (g := Subtype.val) (f := cost) Subtype.val_injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg small fun x _ _ => by
      unfold cost
      rw [G.edgeTo_star]
      positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 8 / z))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (available_target_bound (G := G) R F dis sub i) (by positivity))
  unfold cost
  exact le_of_eq (by field_simp)

/-- The weighted first-selection test controls all arrivals at one core. -/
theorem replacement_mean (dis : Disjoint H L) (sub : T ⊆ L)
    (dp : 0 < d) (zp : 0 < z)
    (budget : ∑ x ∈ H, G.edgeTo T x / d * f x ≤ 3 * η * d + err d) :
    (∑ i ∈ touch, (f i.val : ℝ) / (z * d / 8) *
      ∑ y, (if y ∈ T then (1 : ℝ) else 0) * (G.star (available G R F H L i) y).card) ≤
      (24 * η * d + 8 * err d) / z := by
  refine (replacement_cost R F f touch dis sub dp zp).trans ?_
  exact (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ 8 / z)).trans_eq (by ring)

/-- Summing all incoming multiplicities at v costs at most d, so the
singleton mean can be bounded without a separate multiplicity factor. -/
theorem replacement_singleton (dis : Disjoint H L) (hv : v ∈ L)
    (dp : 0 < d) (zp : 0 < z) (fx : ∀ x, (f x : ℝ) ≤ 2 * (Real.log d) ^ 2)
    (degree : G.deg v ≤ d) :
    (∑ i ∈ touch, (f i.val : ℝ) / (z * d / 8) *
      ∑ y, (if y ∈ ({v} : Finset V) then (1 : ℝ) else 0) *
        (G.star (available G R F H L i) y).card) ≤ 32 / z * (Real.log d) ^ 2 := by
  have pos : (0 : ℝ) < d := by positivity
  have cap : ∑ x ∈ H, G.edgeTo {v} x ≤ (d : ℝ) := by
    rw [G.sum_edgeTo_comm, sum_singleton]
    exact (G.edgeTo_le_deg H v).trans (Nat.cast_le.mpr degree)
  have budget : ∑ x ∈ H, G.edgeTo {v} x / d * f x ≤ 2 * (Real.log d) ^ 2 := by
    calc
      _ ≤ ∑ x ∈ H, G.edgeTo {v} x / d * (2 * (Real.log d) ^ 2) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (fx x) ?_
        rw [G.edgeTo_star]
        positivity
      _ = ((∑ x ∈ H, G.edgeTo {v} x) / d) * (2 * (Real.log d) ^ 2) := by
        simp only [div_eq_mul_inv, ← sum_mul]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one pos).mpr cap)
  refine (replacement_cost R F f touch dis (singleton_subset_iff.mpr hv) dp zp).trans ?_
  refine (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ 8 / z)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (Real.log d)]) zp.le

end
end MultiTotal.Protect
