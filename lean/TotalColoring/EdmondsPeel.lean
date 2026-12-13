import TotalColoring.EdmondsPeelBound
import TotalColoring.EdmondsPeelMix

/-! Peeling either reduces the support or makes a nontrivial odd cut tight. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {l r : E → V} {w : E → ℝ}

theorem Feasible.peel (h : Feasible l r w)
    (loose : ∀ S : Finset V, Odd S.card → 1 < S.card → S.card + 1 < Fintype.card V →
      1 < wt w (cross l r S)) {M : Finset E} (hm : Perfect l r w M) :
    Decomposes l r w ∨ ∃ u : E → ℝ, Feasible l r u ∧
      (Decomposes l r u → Decomposes l r w) ∧
      ((univ.filter fun e => 0 < u e) ⊂ (univ.filter fun e => 0 < w e) ∨
        ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ S.card + 1 < Fintype.card V ∧
          wt u (cross l r S) = 1) := by
  obtain ⟨a, c⟩ := Peeling.limit h loose hm
  let raw (e : E) := w e - (if e ∈ M then a else 0)
  have nn (e : E) : 0 ≤ raw e := by
    unfold raw
    apply sub_nonneg.mpr
    split
    · exact c.edge e ‹e ∈ M›
    · exact h.nn e
  have below (e : E) : raw e ≤ w e := by
    unfold raw
    exact sub_le_self _ (by split <;> first | exact c.pos.le | exact le_rfl)
  have loop (e : E) (same : l e = r e) : raw e = 0 :=
    le_antisymm ((below e).trans_eq (h.loop e same)) (nn e)
  have raw_sum (T : Finset E) : wt raw T = wt w T - ((M ∩ T).card : ℝ) * a := by
    unfold wt raw
    rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_comm T M, sum_const,
      nsmul_eq_mul]
  have unit (v : V) : wt raw (cross l r {v}) = 1 - a := by
    rw [raw_sum, h.unit, hm.2, Nat.cast_one, one_mul]
  by_cases eq : a = 1
  · apply Or.inl
    apply Peeling.atom hm
    intro e
    have zero : raw e = 0 := by
      by_cases same : l e = r e
      · exact loop e same
      have mem : e ∈ cross l r {l e} := by simp [Ne.symm same]
      have low : raw e ≤ wt raw (cross l r {l e}) :=
        single_le_sum (f := raw) (fun f _ => nn f) mem
      rw [unit, eq, sub_self] at low
      exact le_antisymm low (nn e)
    unfold raw at zero
    rw [eq] at zero
    exact sub_eq_zero.mp zero
  have lt := lt_of_le_of_ne c.le eq
  have pos := sub_pos.mpr lt
  let u (e : E) := raw e / (1 - a)
  have total (T : Finset E) : wt u T = wt raw T / (1 - a) := by
    simp only [wt, u, div_eq_mul_inv, sum_mul]
  have hu : Feasible l r u := by
    refine ⟨fun e => div_nonneg (nn e) pos.le, ?_, ?_, ?_⟩
    · intro e same
      simp [u, loop e same]
    · intro v
      rw [total, unit, div_self pos.ne']
    · intro S odd
      rw [total, raw_sum, le_div_iff₀ pos]
      linarith only [c.cut S odd]
  have decomp : Decomposes l r u → Decomposes l r w := by
    apply Peeling.mix hm c.pos.le lt
    intro e
    unfold u
    rw [mul_div_cancel₀ _ pos.ne']
    unfold raw
    ring
  refine Or.inr ⟨u, hu, decomp, ?_⟩
  rcases c.hit with one | ⟨e, he, we⟩ | ⟨S, odd, lo, hi, hit⟩
  · exact (eq one).elim
  · refine Or.inl ⟨?_, ?_⟩
    · intro f hf
      have p : 0 < raw f := (div_pos_iff_of_pos_right pos).mp (mem_filter.mp hf).2
      exact mem_filter.mpr ⟨mem_univ _, p.trans_le (below f)⟩
    · intro sub
      have ue : u e = 0 := by simp [u, raw, he, we]
      have p : 0 < u e := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _, hm.1 e he⟩))).2
      exact p.ne' ue
  · refine Or.inr ⟨S, odd, lo, hi, ?_⟩
    rw [total, raw_sum, div_eq_iff pos.ne']
    linarith only [hit]

end
end TotalColoring.Edmonds
