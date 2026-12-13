import TotalColoring.EdmondsData

/-! A positive edge leaving a component of the graph after a deletion
must meet a deleted vertex. Summing the odd cut inequalities therefore
gives Tutte's condition, even when several edge names have the same ends. -/

namespace TotalColoring.Edmonds

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V E : Type}

def positiveGraph (l r : E → V) (w : E → ℝ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, 0 < w e ∧ s(l e, r e) = s(x, y)
  symm.symm _ _ h := by
    obtain ⟨ne, e, pos, eq⟩ := h
    exact ⟨ne.symm, e, pos, eq.trans Sym2.eq_swap⟩
  loopless.irrefl _ h := h.1 rfl

private abbrev residual (G : SimpleGraph V) (U : Set V) := (⊤ : G.Subgraph).deleteVerts U

variable [Fintype V] {G : SimpleGraph V} {U : Set V}

private def block (c : (residual G U).coe.ConnectedComponent) : Finset V :=
  (Subtype.val '' c.supp).toFinset

private theorem outside {c : (residual G U).coe.ConnectedComponent} {x : V}
    (hx : x ∈ block c) : x ∉ U := by
  obtain ⟨a, _, rfl⟩ := Set.mem_toFinset.mp hx
  exact a.property.2

private theorem common {c d : (residual G U).coe.ConnectedComponent} {x : V}
    (hc : x ∈ block c) (hd : x ∈ block d) : c = d := by
  obtain ⟨a, ha, rfl⟩ := Set.mem_toFinset.mp hc
  obtain ⟨b, hb, eq⟩ := Set.mem_toFinset.mp hd
  have same : b = a := Subtype.ext eq
  subst b
  exact ConnectedComponent.eq_of_common_vertex ha hb

private theorem leaves {c : (residual G U).coe.ConnectedComponent} {x y : V}
    (adj : G.Adj x y) (hx : x ∈ block c) (hy : y ∉ block c) : y ∈ U := by
  by_contra no
  have edge : (residual G U).Adj x y :=
    Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _, outside hx, Set.mem_univ _, no, adj⟩
  have hit : x ∈ Subtype.val '' c.supp := Set.mem_toFinset.mp hx
  have next : y ∈ Subtype.val '' c.supp :=
    ConnectedComponent.mem_coe_supp_of_adj (c := c) hit ⟨Set.mem_univ _, no⟩ edge
  exact hy (Set.mem_toFinset.mpr next)

variable [DecidableEq V] [Fintype E] [DecidableEq E] {l r : E → V} {w : E → ℝ}

private theorem crossing_count (C : Finset (residual G U).coe.ConnectedComponent)
    (e : E) (adj : G.Adj (l e) (r e)) :
    (C.filter fun c => e ∈ cross l r (block c)).card ≤
      (U.toFinset.filter fun x => e ∈ cross l r {x}).card := by
  let a := if l e ∈ U then r e else l e
  let b := if l e ∈ U then l e else r e
  have ends (c) (hc : e ∈ cross l r (block (G := G) (U := U) c)) :
      a ∈ block c ∧ b ∈ U := by
    have ne := mem_cross.mp hc
    by_cases h : l e ∈ block c
    · have out : r e ∉ block c := fun k => ne (iff_of_true h k)
      simp only [a, b, ite_eq_right (outside h)]
      exact ⟨h, leaves adj h out⟩
    · have inside : r e ∈ block c := by_contra fun k => ne (iff_of_false h k)
      have del := leaves adj.symm inside h
      simp only [a, b, ite_eq_left del]
      exact ⟨inside, del⟩
  apply card_le_card_of_injOn (fun _ => b)
  · intro c hc
    refine mem_filter.mpr ⟨Set.mem_toFinset.mpr (ends c (mem_filter.mp hc).2).2, ?_⟩
    by_cases h : l e ∈ U <;> simp [b, h, adj.ne, adj.ne.symm]
  · intro c hc d hd _
    exact common (ends c (mem_filter.mp hc).2).1 (ends d (mem_filter.mp hd).2).1

omit [Fintype V] in
private theorem cut_totals {I : Type} (T : Finset I) (S : I → Finset V)
    (l r : E → V) (w : E → ℝ) :
    ∑ i ∈ T, wt w (cross l r (S i)) =
      ∑ e, ((T.filter fun i => e ∈ cross l r (S i)).card : ℝ) * w e := by
  have write (i : I) : wt w (cross l r (S i)) =
      ∑ e, if e ∈ cross l r (S i) then w e else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rfl
  simp_rw [write]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem Feasible.support_tutte (h : Feasible l r w) (U : Set V) :
    ¬(positiveGraph l r w).IsTutteViolator U := by
  let H := residual (positiveGraph l r w) U
  let C := H.coe.oddComponents.toFinset
  have odd (c : H.coe.ConnectedComponent) (hc : c ∈ C) : Odd (block c).card := by
    rw [block, ← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.mem_toFinset (s := H.coe.oddComponents)).mp hc
  have bound : (C.card : ℝ) ≤ U.toFinset.card := by
    calc
      _ = ∑ _c ∈ C, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ C, wt w (cross l r (block c)) :=
        sum_le_sum fun c hc => h.cut _ (odd c hc)
      _ ≤ ∑ x ∈ U.toFinset, wt w (cross l r {x}) := by
        rw [cut_totals C block, cut_totals U.toFinset (fun x => {x})]
        apply sum_le_sum
        intro e _
        rcases (h.nn e).eq_or_lt with zero | pos
        · rw [← zero, mul_zero, mul_zero]
        have ne : l e ≠ r e := fun eq => pos.ne' (h.loop e eq)
        have adj : (positiveGraph l r w).Adj (l e) (r e) := ⟨ne, e, pos, rfl⟩
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (crossing_count C e adj)) pos.le
      _ = U.toFinset.card := by simp [h.unit]
  rw [IsTutteViolator, not_lt, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact Nat.cast_le.mp bound

end
end TotalColoring.Edmonds
