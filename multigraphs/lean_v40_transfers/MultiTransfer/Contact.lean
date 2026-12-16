import MultiTransfer.Screen
import MultiTotalNext.FirstContacts

/-! The transfer tests for the first family use the constraint graph
on the exterior. Only contacts of relative size at most θ contribute
to the light weights. Both tests vanish off the embedded exterior. -/

namespace MultiTotal.First.Contacts

open Finset TotalColoring.Extraction TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V W C : Type} (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    (θ : ℝ) (X : Finset V) (A : Finset (Finset V)) (j : V ↪ W)

private def exterior {B : Type} (X : Finset V) (j : V ↪ W) (f : V → B) (b : B) (y : W) : B :=
  if h : ∃ x ∈ X, j x = y then f h.choose else b

private theorem exterior_map {B : Type} (f : V → B) (b : B) {x : V} (hx : x ∈ X) :
    exterior X j f b (j x) = f x := by
  have h : ∃ v ∈ X, j v = j x := ⟨x,hx,rfl⟩
  rw [exterior, dite_eq_left h, j.injective h.choose_spec.2]

private theorem exterior_off {B : Type} (f : V → B) (b : B) {y : W} (hy : y ∉ X.map j) :
    exterior X j f b y = b := by
  rw [exterior, dite_eq_right (fun h => hy (mem_map.mpr h))]

section Neighborhoods
variable [Fintype V]

def near (y : W) : Finset W :=
  exterior X j (fun x => ((constraint H d θ X A).neighborFinset x).map j) ∅ y

theorem near_map {x : V} (hx : x ∈ X) :
    near H d θ X A j (j x) = ((constraint H d θ X A).neighborFinset x).map j :=
  exterior_map X j _ _ hx

theorem near_off {y : W} (hy : y ∉ X.map j) : near H d θ X A j y = ∅ :=
  exterior_off X j _ _ hy

theorem near_symm {x y : W} (hy : y ∈ near H d θ X A j x) :
    x ∈ near H d θ X A j y := by
  by_cases hx : x ∈ X.map j
  · obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    rw [near_map H d θ X A j hv] at hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
    have adj := ((constraint H d θ X A).mem_neighborFinset v u).mp hu
    rw [near_map H d θ X A j adj.2.1]
    exact mem_map.mpr ⟨v,((constraint H d θ X A).mem_neighborFinset u v).mpr adj.symm,rfl⟩
  rw [near_off H d θ X A j hx] at hy
  exact False.elim (notMem_empty _ hy)

variable {H d θ X A} {z : ℝ} [Fintype W] [DecidableEq W] {S : Finset W}
    {w : ℕ} {cap τ : ℝ}

def screen (hc : MultiTotal.First.Contacts H d z X A) (j : V ↪ W)
    (D : System C S w (cap / d) τ) (incl : ∀ x ∈ X, j x ∈ S)
    (hd : 5 ≤ d) (row : τ + 5 * cap ≤ 1 / 2) (ht : 0 < θ) (pos : 0 ≤ z)
    (tiny : 100 * z ≤ θ ^ 3 / 100) : D.Screen where
  near := near H d θ X A j
  sub y := by
    by_cases hy : y ∈ X.map j
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      rw [near_map H d θ X A j hx]
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact incl u ((hc.neighbors (by omega) ht pos tiny x).1 hu)
    rw [near_off H d θ X A j hy]
    exact empty_subset _
  flip _ _ := ⟨near_symm H d θ X A j, near_symm H d θ X A j⟩
  bound y _ := by
    by_cases hy : y ∈ X.map j
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      rw [near_map H d θ X A j hx, card_map, SimpleGraph.card_neighborFinset_eq_degree]
      exact (hc.neighbors (by omega) ht pos tiny x).2
    rw [near_off H d θ X A j hy, card_empty]
    exact Nat.zero_le _
  big := hd
  row := row

end Neighborhoods

def light (s : ↥A) (y : W) : ℝ :=
  exterior X j (fun x =>
    if degreeTo H s.val x / d ≤ θ then degreeTo H s.val x / d else 0) 0 y

theorem light_map (s : ↥A) {x : V} (hx : x ∈ X) :
    light H d θ X A j s (j x) =
      if degreeTo H s.val x / d ≤ θ then degreeTo H s.val x / d else 0 :=
  exterior_map X j _ _ hx

theorem light_off (s : ↥A) {y : W} (hy : y ∉ X.map j) : light H d θ X A j s y = 0 :=
  exterior_off X j _ _ hy

theorem light_le (s : ↥A) {x : V} (hx : x ∈ X) :
    light H d θ X A j s (j x) ≤ degreeTo H s.val x / d := by
  rw [light_map H d θ X A j s hx]
  split
  · exact le_rfl
  · exact div_nonneg (degreeTo_nonneg H s.val x) (Nat.cast_nonneg _)

variable {H d θ X A} {z : ℝ} [Fintype V] [Fintype W]

theorem light_bounds (hc : MultiTotal.First.Contacts H d z X A) (j : V ↪ W)
    (S : Finset W) (hd : 0 < d) (ht : 0 < θ) :
    (∀ s y, 0 ≤ light H d θ X A j s y) ∧
    (∀ s, ∑ y ∈ S, light H d θ X A j s y ≤ (100*z)*d) ∧
    (∀ y, ∑ s, light H d θ X A j s y ≤ 1) ∧
    (∀ s y, light H d θ X A j s y ≤ θ) := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have nn (s : ↥A) (y : W) : 0 ≤ light H d θ X A j s y := by
    by_cases hy : y ∈ X.map j
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      rw [light_map H d θ X A j s hx]
      split
      · exact div_nonneg (degreeTo_nonneg H s.val x) dp.le
      · exact le_rfl
    exact (light_off H d θ X A j s hy).ge
  refine ⟨nn,?_,?_,?_⟩
  · intro s
    calc
      _ ≤ ∑ y, light H d θ X A j s y := sum_le_sum_of_subset_of_nonneg
        (subset_univ S) (fun y _ _ => nn s y)
      _ = ∑ y ∈ X.map j, light H d θ X A j s y :=
        (sum_subset (subset_univ _) fun _ _ hy => light_off H d θ X A j s hy).symm
      _ ≤ ∑ x ∈ X, degreeTo H s.val x / d := by
        rw [sum_map]
        exact sum_le_sum fun _ hx => light_le H d θ X A j s hx
      _ ≤ _ := by
        apply le_of_mul_le_mul_right _ dp
        rw [sum_mul]
        simp only [div_mul_cancel₀ _ dp.ne']
        exact (hc.bound s.val s.property).trans_eq (by ring)
  · intro y
    by_cases hy : y ∈ X.map j
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      refine (sum_le_sum (s := univ) (fun s _ => light_le H d θ X A j s hx)).trans ?_
      apply le_of_mul_le_mul_right _ dp
      rw [sum_mul, one_mul]
      simp only [div_mul_cancel₀ _ dp.ne']
      exact (sum_attach A (fun s => degreeTo H s x)).trans_le (hc.row x)
    simp [fun s => light_off H d θ X A j s hy]
  · intro s y
    by_cases hy : y ∈ X.map j
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      rw [light_map H d θ X A j s hx]
      split
      · assumption
      · exact ht.le
    rw [light_off H d θ X A j s hy]
    exact ht.le

end
end MultiTotal.First.Contacts
