import TotalColoring.SplitEdgeCount
import TotalColoring.EdmondsData

/-! A small nonempty set has at least one full degree of edges
leaving it. Simplicity suffices up to the degree. For larger sets
the gap controls the internal edge count. -/

namespace TotalColoring.Split.Orients

open Finset

variable {V : Type} [DecidableEq V] {A : Finset (V × V)}

private theorem crossing_count (A : Finset (V × V)) (S : Finset V) :
    (Edmonds.cross (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) S).card =
      (A.filter fun e => ¬ (e.1 ∈ S ↔ e.2 ∈ S)).card := by
  apply card_bij (fun e _ => e.val)
  · intro e he
    rw [Edmonds.mem_cross] at he
    exact mem_filter.mpr ⟨e.property, he⟩
  · intro _ _ _ _ eq
    exact Subtype.ext eq
  · intro e he
    obtain ⟨ha, diff⟩ := mem_filter.mp he
    exact ⟨⟨e, ha⟩, Edmonds.mem_cross.mpr diff, rfl⟩

omit [DecidableEq V] in
private theorem simple_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * Split.edges G S + (S.card : ℝ) ≤ S.card * (S.card : ℝ) := by
  let L := G.induce (S : Set V)
  have size : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  have bound : 2 * L.edgeFinset.card + S.card ≤ S.card * S.card := by
    calc
      _ = ∑ x, (L.degree x + 1) := by
        rw [sum_add_distrib, L.sum_degrees_eq_twice_card_edges, sum_const, smul_eq_mul,
          mul_one, card_univ, size]
      _ ≤ ∑ _x : ↥(S : Set V), S.card := by
        apply sum_le_sum
        intro x _
        exact (L.degree_lt_card_verts x).trans_eq size
      _ = _ := by rw [sum_const, smul_eq_mul, card_univ, size]
  unfold Split.edges
  exact_mod_cast bound

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : Orients G A)
include h

theorem cut_mass (S : Finset V) :
    ((∑ x ∈ S, G.degree x : ℕ) : ℝ) = 2 * Split.edges G S +
      (Edmonds.cross (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) S).card := by
  simp_rw [← h.degrees]
  unfold outgoing incoming
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter A S Prod.fst,
    sum_card_fiberwise_eq_card_filter A S Prod.snd, Nat.cast_add, h.edge_mass,
    mass_internal, crossing_count]
  unfold internal
  simp only [← sum_boole, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;> norm_num [a, b]

theorem cut_unit (x : V) :
    (Edmonds.cross (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) {x}).card =
      G.degree x := by
  have empty : internal A {x} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨y, z⟩ he
    simp only [internal, mem_filter, mem_singleton] at he
    obtain ⟨ha, rfl, rfl⟩ := he
    exact h.unique ha ha
  have eq := h.cut_mass {x}
  simp only [sum_singleton, h.edge_mass, mass_internal, empty, card_empty, Nat.cast_zero,
    mul_zero, zero_add] at eq
  exact_mod_cast eq.symm

theorem cut_bound {k N : ℕ} {b : ℝ} (reg : G.IsRegularOfDegree k) (kb : 1 ≤ b * k)
    (gap : ∀ S : Finset V, S.card ≤ N → 2 * Split.edges G S ≤ (1 - b) * k * S.card)
    (S : Finset V) (ne : S.Nonempty) (sm : S.card ≤ N) :
    k ≤ (Edmonds.cross (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) S).card := by
  have mass := h.cut_mass S
  have total : ∑ x ∈ S, G.degree x = S.card * k := by
    calc
      _ = ∑ _x ∈ S, k := sum_congr rfl fun x _ => reg x
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [total, Nat.cast_mul] at mass
  apply (Nat.cast_le (α := ℝ)).mp
  by_cases small : S.card ≤ k
  · have one : (1 : ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr ne)
    have le : (S.card : ℝ) ≤ k := by exact_mod_cast small
    linarith only [mass, simple_bound G S,
      mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr le)]
  · have le : (k : ℝ) ≤ S.card := by exact_mod_cast (le_of_not_ge small)
    have bk := mul_le_mul_of_nonneg_right kb (Nat.cast_nonneg (α := ℝ) S.card)
    linarith only [mass, gap S sm, le, bk]

end TotalColoring.Split.Orients
