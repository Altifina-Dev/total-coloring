import TotalColoring.EdmondsData

/-! When two laws choose one edge of a common cut with the same
marginals, couple them by that edge. The overlap in the union is
exactly the chosen cut edge, since away from the cut one marginal
vanishes on each edge. -/

namespace TotalColoring.Edmonds

open Finset
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]
variable {w u v : E → ℝ} {p q : Finset E → ℝ} {C : Finset E}

private theorem edge_pos (hp : Marginals u p) {M : Finset E} (hm : 0 < p M)
    {e : E} (he : e ∈ M) : 0 < u e := by
  rw [← hp.2.2 e]
  have bound := single_le_sum (f := fun N : Finset E => if e ∈ N then p N else 0)
    (fun N _ => by split <;> [exact hp.1 N; exact le_rfl]) (mem_univ M)
  exact hm.trans_le (by simpa only [ite_eq_left he] using bound)

private def bridge (w : E → ℝ) (C : Finset E) (p q : Finset E → ℝ) (M N : Finset E) : ℝ :=
  if M ∩ C = N ∩ C then p M * q N / wt w (M ∩ C) else 0

omit [Fintype E] in
private theorem bridge_symm (w : E → ℝ) (C : Finset E) (p q : Finset E → ℝ) (M N : Finset E) :
    bridge w C p q M N = bridge w C q p N M := by
  by_cases h : M ∩ C = N ∩ C
  · rw [bridge, bridge, ite_eq_left h, ite_eq_left h.symm, h, mul_comm]
  · rw [bridge, bridge, ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem bridge_support (hp : Marginals u p) (hq : Marginals v q)
    {M N : Finset E} (h : bridge w C p q M N ≠ 0) :
    0 < p M ∧ 0 < q N ∧ M ∩ C = N ∩ C := by
  refine ⟨(hp.1 M).lt_of_ne (fun eq => h ?_), (hq.1 N).lt_of_ne (fun eq => h ?_), ?_⟩
  · simp [bridge, ← eq]
  · simp [bridge, ← eq]
  · by_contra ne
    exact h (ite_eq_right ne)

private theorem bridge_nonneg (hp : Marginals u p) (hq : Marginals v q)
    (common : ∀ e ∈ C, u e = w e ∧ v e = w e) (M N : Finset E) :
    0 ≤ bridge w C p q M N := by
  by_cases h : bridge w C p q M N = 0
  · exact h.ge
  obtain ⟨hm, hn, eq⟩ := bridge_support hp hq h
  rw [bridge, ite_eq_left eq]
  apply div_nonneg (mul_nonneg hm.le hn.le)
  unfold wt
  apply sum_nonneg
  intro e he
  obtain ⟨em, ec⟩ := mem_inter.mp he
  rw [← (common e ec).1]
  exact (edge_pos hp hm em).le

private theorem bridge_row (hp : Marginals u p) (hq : Marginals v q)
    (hit : ∀ M, 0 < p M → (M ∩ C).card = 1)
    (hit' : ∀ M, 0 < q M → (M ∩ C).card = 1)
    (common : ∀ e ∈ C, u e = w e ∧ v e = w e) (M : Finset E) :
    (∑ N, bridge w C p q M N) = p M := by
  by_cases hz : p M = 0
  · simp [bridge, hz]
  have hm := (hp.1 M).lt_of_ne (Ne.symm hz)
  obtain ⟨e, he⟩ := card_eq_one.mp (hit M hm)
  obtain ⟨em, ec⟩ := mem_inter.mp (show e ∈ M ∩ C by simp [he])
  have pos : 0 < w e := (edge_pos hp hm em).trans_eq (common e ec).1
  calc
    (∑ N, bridge w C p q M N) =
        ∑ N : Finset E, p M * (if e ∈ N then q N else 0) / w e := by
      apply sum_congr rfl
      intro N _
      by_cases hzero : q N = 0
      · simp [bridge, hzero]
      obtain ⟨f, hf⟩ := card_eq_one.mp (hit' N ((hq.1 N).lt_of_ne (Ne.symm hzero)))
      have eq : M ∩ C = N ∩ C ↔ e ∈ N := by
        have mem : e ∈ N ↔ e ∈ N ∩ C := by simp [ec]
        rw [he, mem, hf]
        simp
      unfold bridge
      rw [if_congr eq rfl rfl, he]
      by_cases en : e ∈ N <;> simp [wt, en]
    _ = p M := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← div_eq_mul_inv, hq.2.2, (common e ec).2, mul_div_cancel_right₀ _ pos.ne']

private def pushUnion (k : Finset E → Finset E → ℝ) (T : Finset E) : ℝ :=
  ∑ M, ∑ N, if M ∪ N = T then k M N else 0

private theorem pushUnion_symm (k : Finset E → Finset E → ℝ) :
    pushUnion k = pushUnion (fun M N => k N M) := by
  funext T
  unfold pushUnion
  rw [sum_comm]
  apply sum_congr rfl
  intro N _
  apply sum_congr rfl
  intro M _
  rw [union_comm]

private theorem pushUnion_sum (k : Finset E → Finset E → ℝ) (f : Finset E → ℝ) :
    (∑ T, f T * pushUnion k T) = ∑ M, ∑ N, f (M ∪ N) * k M N := by
  simp only [pushUnion, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro M _
  rw [sum_comm]
  apply sum_congr rfl
  intro N _
  simp [mul_ite]

private theorem pushUnion_first (k : Finset E → Finset E → ℝ) (hp : Marginals u p)
    (row : ∀ M, (∑ N, k M N) = p M) (e : E)
    (keep : ∀ M N, k M N ≠ 0 → e ∈ N → e ∈ M) :
    (∑ T : Finset E, if e ∈ T then pushUnion k T else 0) = u e := by
  have eq := pushUnion_sum k (fun T => if e ∈ T then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at eq
  rw [eq, ← hp.2.2 e]
  apply sum_congr rfl
  intro M _
  by_cases em : e ∈ M
  · simp [em, row]
  rw [ite_eq_right em]
  apply sum_eq_zero
  intro N _
  split
  · rename_i h
    by_contra nz
    exact em (keep M N nz ((mem_union.mp h).resolve_left em))
  · rfl

theorem join (hp : Marginals u p) (hq : Marginals v q)
    (hit : ∀ M, 0 < p M → (M ∩ C).card = 1)
    (hit' : ∀ M, 0 < q M → (M ∩ C).card = 1)
    (common : ∀ e ∈ C, u e = w e ∧ v e = w e)
    (apart : ∀ e ∉ C, (u e = w e ∧ v e = 0) ∨ (u e = 0 ∧ v e = w e)) :
    ∃ t, Marginals w t ∧ ∀ T, 0 < t T →
      ∃ M N, 0 < p M ∧ 0 < q N ∧ M ∩ C = N ∩ C ∧ T = M ∪ N := by
  let k := bridge w C p q
  have row : ∀ M, (∑ N, k M N) = p M := bridge_row hp hq hit hit' common
  have col (N : Finset E) : (∑ M, k M N) = q N := by
    calc
      (∑ M, k M N) = ∑ M, bridge w C q p N M :=
        sum_congr rfl fun M _ => bridge_symm w C p q M N
      _ = q N := bridge_row hq hp hit' hit (fun e he => (common e he).symm) N
  refine ⟨pushUnion k, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro T
    unfold pushUnion
    refine sum_nonneg fun M _ => sum_nonneg fun N _ => ?_
    split
    · exact bridge_nonneg hp hq common M N
    · exact le_rfl
  · simpa only [one_mul, row, hp.2.1] using pushUnion_sum k (fun _ => 1)
  · intro e
    by_cases ec : e ∈ C
    · rw [← (common e ec).1]
      apply pushUnion_first k hp row
      intro M N nz en
      have same := (bridge_support hp hq nz).2.2
      exact (mem_inter.mp (same.symm ▸ (mem_inter.mpr ⟨en, ec⟩) : e ∈ M ∩ C)).1
    rcases apart e ec with ⟨eq, zero⟩ | ⟨zero, eq⟩
    · rw [← eq]
      apply pushUnion_first k hp row
      intro M N nz en
      exact ((edge_pos hq (bridge_support hp hq nz).2.1 en).ne' zero).elim
    · rw [← eq, pushUnion_symm]
      apply pushUnion_first _ hq col
      intro N M nz em
      exact ((edge_pos hp (bridge_support hp hq nz).1 em).ne' zero).elim
  · intro T pos
    by_contra no
    apply pos.ne'
    unfold pushUnion
    refine sum_eq_zero fun M _ => sum_eq_zero fun N _ => ?_
    split
    · rename_i eq
      by_contra nz
      obtain ⟨hm, hn, same⟩ := bridge_support hp hq nz
      exact no ⟨M, N, hm, hn, same, eq.symm⟩
    · rfl

end
end TotalColoring.Edmonds
