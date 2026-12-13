import TotalColoring.SplitParity

/-! A set of vertices sees at least half the sum of its degrees in
distinct edges. Peeling off vertices of degree at most two preserves
the strict excess of edges over twice the number of vertices. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {E W : Type} (R : W → E → Prop) (A : Finset E) (S : Finset W)

def touches := A.filter fun e => ∃ x ∈ S, R x e

private theorem incidence_sum :
    ∑ x ∈ S, deg R A x = ∑ e ∈ touches R A S, (S.filter fun x => R x e).card := by
  calc
    _ = ∑ e ∈ A, (S.filter fun x => R x e).card := by
      simp only [deg, card_filter]
      rw [sum_comm]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro e he no
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      exact no (mem_filter.mpr ⟨he, x, mem_filter.mp hx⟩)

variable [DecidableEq W]

theorem touches_bound (ends : ∀ e ∈ A, ∃ x y, Ends R e x y) {k : ℕ}
    (lo : ∀ x ∈ S, k ≤ deg R A x) : k * S.card ≤ 2 * (touches R A S).card := by
  have two (e : E) (he : e ∈ touches R A S) : (S.filter fun x => R x e).card ≤ 2 := by
    obtain ⟨x, y, h⟩ := ends e (mem_filter.mp he).1
    have sub : (S.filter fun z => R z e) ⊆ {x, y} := by
      intro z hz
      rw [mem_insert, mem_singleton]
      exact (h.2 z).mp (mem_filter.mp hz).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have le := (sum_le_sum lo).trans ((incidence_sum R A S).le.trans (sum_le_sum two))
  simpa only [sum_const, smul_eq_mul, mul_comm k, mul_comm 2] using le

theorem dense_core (ends : ∀ e ∈ A, ∃ x y, Ends R e x y)
    (inside : ∀ e ∈ A, ∀ x, R x e → x ∈ S) (big : 2 * S.card < A.card) :
    ∃ U ⊆ S, ∃ B ⊆ A, U.Nonempty ∧ (∀ e ∈ B, ∀ x, R x e → x ∈ U) ∧
      ∀ x ∈ U, 3 ≤ deg R B x := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases low : ∃ x ∈ S, deg R A x < 3
    · obtain ⟨x, hx, small⟩ := low
      let F := A.filter fun e => ¬R x e
      have sub : F ⊆ A := filter_subset _ _
      have remain : ∀ e ∈ F, ∀ y, R y e → y ∈ S.erase x := by
        intro e he y hy
        refine mem_erase.mpr ⟨?_, inside e (sub he) y hy⟩
        exact fun eq => (mem_filter.mp he).2 (eq ▸ hy)
      have count : deg R A x + F.card = A.card :=
        card_filter_add_card_filter_not (s := A) (R x)
      have excess : 2 * (S.erase x).card < F.card := by
        have nonempty : 0 < S.card := card_pos.mpr ⟨x, hx⟩
        rw [card_erase_of_mem hx]
        omega
      obtain ⟨U, us, B, bf, good⟩ := ih (S.erase x) (erase_ssubset hx) F
        (fun e he => ends e (sub he)) remain excess
      exact ⟨U, us.trans (erase_subset _ _), B, bf.trans sub, good⟩
    · obtain ⟨e, he⟩ := card_pos.mp (show 0 < A.card by omega)
      obtain ⟨x, y, h⟩ := ends e he
      have hx := inside e he x ((h.2 x).mpr (.inl rfl))
      exact ⟨S, Subset.refl _, A, Subset.refl _, ⟨x, hx⟩, inside,
        fun z hz => le_of_not_gt fun lt => low ⟨z, hz, lt⟩⟩

end
end TotalColoring.Split
