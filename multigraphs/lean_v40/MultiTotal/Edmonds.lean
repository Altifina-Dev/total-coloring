import MultiTotal.UniformBridge
import TotalColoring.Edmonds

/-!
# Lemma 7.1, the matching polytope on named edges

Use the perfect matching decomposition from v66. In the doubled graph the
edge between the two copies of a vertex receives its unused weight. For
an odd set of vertices in the double, the symmetric difference of its two
projections is odd. The links there and the original edges crossing that
difference give the required lower bound on the weight of the cut.
-/

namespace MultiTotal.Graph

open Finset TotalColoring TotalColoring.Edmonds
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V]

private def side (Y : Finset (Bool × V)) (i : Bool) : Finset V :=
  univ.filter fun x => (i, x) ∈ Y

private def diff (Y : Finset (Bool × V)) : Finset V :=
  univ.filter fun x => ¬ (x ∈ side Y false ↔ x ∈ side Y true)

private theorem mem_diff {Y : Finset (Bool × V)} {x : V} :
    x ∈ diff Y ↔ ¬ (x ∈ side Y false ↔ x ∈ side Y true) := by
  simp [diff]

private theorem odd_diff (Y : Finset (Bool × V)) (h : Odd Y.card) : Odd (diff Y).card := by
  have count : Y.card = (side Y true).card + (side Y false).card := by
    calc
      _ = ∑ p : Bool × V, if p ∈ Y then 1 else 0 := by
        rw [← card_filter, filter_mem_eq_inter, univ_inter]
      _ = _ := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, ← card_filter, ← card_filter]
        rfl
  have split : side Y true ∪ side Y false = diff Y ∪ (side Y true ∩ side Y false) := by
    ext x
    simp only [mem_union, mem_inter, mem_diff]
    grind
  have dis : Disjoint (diff Y) (side Y true ∩ side Y false) := by
    rw [disjoint_left]
    intro x hx hboth
    obtain ⟨ht, hf⟩ := mem_inter.mp hboth
    exact mem_diff.mp hx (iff_of_true hf ht)
  have eq := card_union_add_card_inter (side Y true) (side Y false)
  rw [split, card_union_of_disjoint dis] at eq
  rw [Nat.odd_iff] at h ⊢
  omega

private def weight (w : E → ℝ) (s : V → ℝ) : (Bool × E) ⊕ V → ℝ
  | .inl (_, e) => w e
  | .inr v => s v

variable [Fintype E] (G : Graph V E) (w : E → ℝ)

private theorem double_cut (s : V → ℝ) (Y : Finset (Bool × V)) :
    wt (weight w s) (cross (first G.a) (last G.b) Y) =
      wt w (cross G.a G.b (side Y true)) + wt w (cross G.a G.b (side Y false)) +
      wt s (diff Y) := by
  rw [wt, cross, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [wt, cross, sum_filter, first, last, weight, diff, side, mem_filter, mem_univ, true_and]
  congr 6

private theorem cross_bound (hn : ∀ e, 0 ≤ w e) (Y : Finset (Bool × V)) :
    wt w (cross G.a G.b (diff Y)) ≤
      wt w (cross G.a G.b (side Y true)) + wt w (cross G.a G.b (side Y false)) := by
  have sub : cross G.a G.b (diff Y) ⊆
      cross G.a G.b (side Y true) ∪ cross G.a G.b (side Y false) := by
    intro e he
    rw [mem_union, mem_cross, mem_cross]
    by_contra no
    have a := not_not.mp (not_or.mp no).1
    have b := not_not.mp (not_or.mp no).2
    apply mem_cross.mp he
    rw [mem_diff, mem_diff, a, b]
  unfold wt
  apply (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => hn e)).trans
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => hn e)

omit [Fintype V] in
private theorem weighted_degree (X : Finset V) :
    (∑ v ∈ X, ∑ e ∈ G.star univ v, w e) =
      2 * (∑ e ∈ G.inside X, w e) + wt w (cross G.a G.b X) := by
  have ends (e : E) :
      (∑ v ∈ X, if G.Inc v e then w e else 0) =
        (if G.a e ∈ X then w e else 0) + (if G.b e ∈ X then w e else 0) := by
    have split (v : V) : (if G.Inc v e then w e else 0) =
        (if G.a e = v then w e else 0) + (if G.b e = v then w e else 0) := by
      by_cases h : G.a e = v
      · have hb : G.b e ≠ v := fun eq => G.ne e (h.trans eq.symm)
        simp [Inc, h, hb]
      · simp [Inc, h]
    simp_rw [split]
    simp [sum_add_distrib]
  simp only [star, sum_filter]
  rw [sum_comm]
  simp_rw [ends]
  rw [G.edmonds_cross, wt, inside, boundary, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases a : G.a e ∈ X <;> by_cases b : G.b e ∈ X <;> simp [a, b, two_mul]

private def unused (v : V) : ℝ := 1 - ∑ e ∈ G.star univ v, w e

private theorem unit_double (p : Bool × V) :
    wt (weight w (G.unused w)) (cross (first G.a) (last G.b) {p}) = 1 := by
  obtain ⟨i, x⟩ := p
  have proj (j : Bool) : side {(i, x)} j = if j = i then {x} else ∅ := by
    ext y
    by_cases h : j = i <;> simp [side, h]
  have link : diff {(i, x)} = {x} := by
    ext y
    cases i <;> simp [mem_diff, side]
  have nil : cross G.a G.b ∅ = ∅ := by simp [cross]
  rw [G.double_cut, proj, proj, link]
  cases i <;> simp [nil, G.edmonds_unit, wt, unused]

private theorem matching_feasible (hn : ∀ e, 0 ≤ w e)
    (hv : ∀ v, (∑ e ∈ G.star univ v, w e) ≤ 1)
    (ho : ∀ X : Finset V, Odd X.card → (∑ e ∈ G.inside X, w e) ≤ ((X.card : ℝ) - 1) / 2) :
    Feasible (first G.a) (last G.b) (weight w (G.unused w)) := by
  refine ⟨?_, ?_, G.unit_double w, ?_⟩
  · rintro (⟨_, e⟩ | x)
    · exact hn e
    · exact sub_nonneg.mpr (hv x)
  · rintro (⟨i, e⟩ | x) h
    · exact (G.ne e (congrArg Prod.snd h)).elim
    · exact (Bool.false_ne_true (congrArg Prod.fst h)).elim
  · intro Y odd
    rw [G.double_cut]
    apply le_trans _ (add_le_add_left (G.cross_bound w hn Y) _)
    have slack : wt (G.unused w) (diff Y) =
        ((diff Y).card : ℝ) - ∑ v ∈ diff Y, ∑ e ∈ G.star univ v, w e := by
      simp [wt, unused, sum_sub_distrib]
    linarith only [slack, G.weighted_degree w (diff Y), ho _ (odd_diff Y odd)]

variable [DecidableEq E]

private theorem project_matching
    (h : Decomposes (first G.a) (last G.b) (weight w (G.unused w))) :
    ∃ p : Finset E → ℝ, Marginals w p ∧ (∀ M, 0 < p M → G.Matching M) ∧
      ∀ x, (∑ M, if G.star M x = ∅ then p M else 0) = G.unused w x := by
  obtain ⟨r, hr, hp⟩ := h
  -- The v66 projection lemmas only need one incident edge at each vertex.
  have perfect (M) (pos : 0 < r M) : Perfect (first G.a) (last G.b) (cost 1 1) M := by
    refine ⟨?_, (hp M pos).2⟩
    rintro (_ | _) _ <;> exact zero_lt_one
  let p (M : Finset E) := ∑ T with original T = M, r T
  have agg (P : Finset E → Prop) [DecidablePred P] :
      (∑ M, if P M then p M else 0) = ∑ T, if P (original T) then r T else 0 := by
    have term (M : Finset E) : p M = ∑ T, if original T = M then r T else 0 := sum_filter _ _
    simp_rw [term]
    rw [← sum_filter, sum_comm]
    simp
  refine ⟨p, ⟨fun M => sum_nonneg fun T _ => hr.1 T,
    (sum_fiberwise univ original r).trans hr.2.1, ?_⟩, ?_, ?_⟩
  · intro e
    rw [agg (fun M => e ∈ M)]
    simpa only [mem_original, weight] using hr.2.2 (Sum.inl (false, e))
  · intro M hM
    obtain ⟨T, ht, pos⟩ := (sum_pos_iff_of_nonneg (s := univ.filter fun T => original T = M)
      (fun T _ => hr.1 T)).mp hM
    rw [← (mem_filter.mp ht).2]
    exact (G.edmonds_matching _).mp (perfect T pos).original_matching
  · intro x
    refine (agg (fun M => G.star M x = ∅)).trans ?_
    change _ = weight w (G.unused w) (.inr x)
    rw [← hr.2.2]
    apply sum_congr rfl
    intro T _
    by_cases hz : r T = 0
    · simp [hz]
    · have eq := (perfect T ((hr.1 T).lt_of_ne (Ne.symm hz))).original_miss x
      rw [G.edmonds_miss] at eq
      simp only [eq]

omit [DecidableEq V] in
/-- Lemma 7.1. The distribution is on ordinary matchings of the original
named edges. A vertex is missed with exactly its unused weight. -/
theorem edmonds (hn : ∀ e, 0 ≤ w e)
    (hv : ∀ v, (∑ e ∈ G.star univ v, w e) ≤ 1)
    (ho : ∀ X : Finset V, Odd X.card → (∑ e ∈ G.inside X, w e) ≤ ((X.card : ℝ) - 1) / 2) :
    ∃ p : Finset E → ℝ, Marginals w p ∧ (∀ M, 0 < p M → G.Matching M) ∧
      ∀ x, (∑ M, if G.star M x = ∅ then p M else 0) = 1 - ∑ e ∈ G.star univ x, w e :=
  G.project_matching w (G.matching_feasible w hn hv ho).decompose

end
end MultiTotal.Graph
