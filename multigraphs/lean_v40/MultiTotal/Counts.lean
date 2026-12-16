import MultiTotal.Density

/-! Counting by endpoint incidences. Each edge name contributes separately. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

omit [Fintype E] in
theorem sum_inc (L : Finset E) (S : Finset V) :
    (∑ v ∈ S, (G.star L v).card) = ∑ e ∈ L,
      ((if G.a e ∈ S then 1 else 0) + (if G.b e ∈ S then 1 else 0)) := by
  have row (v : V) :
      (G.star L v).card = ∑ e ∈ L, if G.Inc v e then 1 else 0 := by
    rw [← sum_filter]
    simp [star]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have splitEnds (v : V) : (if G.Inc v e then 1 else 0 : ℕ) =
      (if G.a e = v then 1 else 0) + (if G.b e = v then 1 else 0) := by
    by_cases h : G.a e = v
    · have h' : G.b e ≠ v := fun f => G.ne e (h.trans f.symm)
      simp [Inc, h, h']
    · simp [Inc, h]
  simp_rw [splitEnds]
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]

private theorem sum_test (L : Finset E) :
    L.card = ∑ e : E, if e ∈ L then 1 else 0 := by simp

theorem sum_inside (S : Finset V) :
    (∑ v ∈ S, G.deg v) = 2 * (G.inside S).card + (G.boundary S).card := by
  unfold deg
  rw [G.sum_inc, sum_test (G.inside S), sum_test (G.boundary S), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases a : G.a e ∈ S <;> by_cases b : G.b e ∈ S <;> simp [inside, boundary, a, b]

theorem sum_subset {S Z : Finset V} (h : Z ⊆ S) :
    (∑ v ∈ Z, G.deg v) + (G.inside (S \ Z)).card =
    (G.inside S).card + (G.inside Z).card + (G.boundary S ∩ G.boundary Z).card := by
  unfold deg
  rw [G.sum_inc, sum_test (G.inside (S \ Z)), sum_test (G.inside S),
    sum_test (G.inside Z), sum_test (G.boundary S ∩ G.boundary Z),
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have ca (x : V) : (x ∈ Z ∧ x ∈ S) ∨ (x ∉ Z ∧ x ∈ S) ∨ (x ∉ Z ∧ x ∉ S) := by
    by_cases hz : x ∈ Z
    · exact Or.inl ⟨hz, h hz⟩
    by_cases hs : x ∈ S
    · exact Or.inr (Or.inl ⟨hz, hs⟩)
    exact Or.inr (Or.inr ⟨hz, hs⟩)
  rcases ca (G.a e) with ⟨a, a'⟩|⟨a, a'⟩|⟨a, a'⟩ <;>
    rcases ca (G.b e) with ⟨b, b'⟩|⟨b, b'⟩|⟨b, b'⟩ <;>
      simp [inside, boundary, a, a', b, b']

theorem inside_twice (S : Finset V) :
    (∑ v ∈ S, (G.star (G.inside S) v).card) = 2 * (G.inside S).card := by
  rw [G.sum_inc]
  calc
    _ = ∑ _e ∈ G.inside S, 2 := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨_, a, b⟩ := mem_filter.mp he
      simp [a, b]
    _ = _ := by simp [mul_comm]

theorem star_inside {S : Finset V} {x : V} (hx : x ∈ S) :
    (G.star (G.inside S) x).card = ∑ y ∈ S.erase x, (G.bundle x y).card := by
  have b (y : V) : (G.bundle x y).card =
      ∑ e : E, if e ∈ G.bundle x y then 1 else 0 := sum_test _
  simp_rw [b]
  rw [sum_comm, sum_test (G.star (G.inside S) x)]
  refine sum_congr rfl fun e _ => ?_
  have mem (y : V) : e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have ab := G.ne e
  by_cases a : G.a e = x
  · have ne : G.b e ≠ x := fun h => ab (a.trans h.symm)
    have row (y : V) : e ∈ G.bundle x y ↔ G.b e = y := by
      rw [mem]
      unfold Inc
      grind
    simp_rw [row]
    rw [sum_ite_eq]
    simp [inside, Inc, a, hx, ne]
  by_cases d : G.b e = x
  · have row (y : V) : e ∈ G.bundle x y ↔ G.a e = y := by
      rw [mem]
      unfold Inc
      grind
    simp_rw [row]
    rw [sum_ite_eq]
    simp [inside, Inc, d, hx, a]
  simp_rw [mem]
  simp [Inc, a, d]

variable [Fintype V]

theorem sum_le_degree (S : Finset V) {d : ℕ} (hd : G.delta ≤ d) :
    (∑ v ∈ S, G.deg v) ≤ d * S.card := by
  calc
    _ ≤ ∑ _v ∈ S, d := sum_le_sum fun v _ => (G.deg_le v).trans hd
    _ = _ := by simp [mul_comm]

theorem inside_le_mu (S : Finset V) {p : ℕ} (hm : G.mu ≤ p) :
    2 * (G.inside S).card ≤ p * S.card * (S.card - 1) := by
  rw [← G.inside_twice]
  calc
    _ ≤ ∑ _v ∈ S, (S.card - 1) * p := by
      refine sum_le_sum fun v hv => ?_
      rw [G.star_inside hv]
      exact (sum_le_sum (s := S.erase v) (g := fun _ => p)
        (fun y _ => (G.bundle_le v y).trans hm)).trans_eq (by simp [card_erase_of_mem hv])
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

theorem controlled {p : ℕ} (hm : G.mu ≤ p) (r : ℕ) : G.Controlled r p :=
  fun S _ _ _ => G.inside_le_mu S hm

end
end MultiTotal.Graph
