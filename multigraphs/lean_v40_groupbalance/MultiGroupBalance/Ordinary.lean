import MultiGroupBalance.Parity

/-! Ungrouped cores use the same estimates as in Theorem 5.3 with
the new bound on the total signed difference. The graph here is
the union after removal of paired padding vertices. -/

namespace MultiTotal.GroupBalance

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E} {r : ℕ} (A B : G.Painting (Fin r))

theorem within_average (F : PairedParts V) (good : F.Balanced B)
    (L : Finset V) (left : L ∈ F.parts) {t : ℝ} (load : (∑ i, (A.coverage L i:ℝ)) ≤ t)
    (i : Fin r) : (B.coverage L i:ℝ) ≤ 2 + t/r := by
  let k := ∑ j, B.coverage L j
  have est := Stage.within_mean (B.coverage L) (good.1 L left) k le_rfl i
  have old : (k:ℝ) ≤ t := by
    unfold k
    rw [B.coverage_total_eq A, Nat.cast_sum]
    exact load
  exact est.trans (add_le_add_right (div_le_div_of_nonneg_right old (Nat.cast_nonneg _)) _)

variable [DecidableEq V]

theorem ordinary (L R : Finset V) (D : Finset E)
    (opp : Across G L R D) (sep : Disjoint L R)
    (outer : ∀ e ∈ D, ∀ x ∈ R, ¬ G.Inc x e)
    {d : ℕ} (pos : 1 ≤ d) {β : ℝ}
    (offset : (L.card:ℝ) ≤ R.card + β*d + 2)
    (i : Fin r) (miss : (missed B R i:ℝ) ≤ 2 * 10^8 * (d:ℝ)^((1:ℝ)/3)) :
    (count B L D i:ℝ) ≤ β*d + 3 * 10^8 * (d:ℝ)^((1:ℝ)/3) := by
  have zero : count B R D i = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨mem,inc⟩ := G.mem_star.mp (mem_filter.mp he).1
    exact outer e mem x hx inc
  obtain ⟨t,a,b⟩ := count_pair B L R D opp sep i
  have le : count B L D i + R.card ≤ L.card + missed B R i := by
    have := covered B L i
    have := covered B R i
    omega
  have q : (count B L D i:ℝ) + R.card ≤ L.card + (missed B R i:ℝ) := by exact_mod_cast le
  have one := Real.one_le_rpow (by exact_mod_cast pos : (1:ℝ) ≤ d)
    (by norm_num : (0:ℝ) ≤ 1/3)
  linarith only [q,offset,miss,one]

end
end MultiTotal.GroupBalance
