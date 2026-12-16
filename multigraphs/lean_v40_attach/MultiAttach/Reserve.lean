import MultiAttach.Join
import MultiAttach.Marked

/-! A vertex on the old side either keeps all its marked incidences
or becomes isolated. Only the former vertices can contribute to
the reserve inside a set avoiding the replacement blocks. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i)) [Fintype V] [Fintype E] [Fintype I]
    [∀ i, Fintype (F i)] [∀ i, Fintype (C i)]

local notation "A" => assemble G loc sep H

omit [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (F i)] [∀ i, Fintype (C i)] in
theorem marked_left (R : Finset E) (x : V) (stay : loc x = none) :
    (G.star R x).card ≤ ((A).star (R.map Function.Embedding.inl) (.inl x)).card := by
  rw [assemble,overlay_marked_star,← (target_left loc x x).mpr ⟨stay,rfl⟩]
  exact card_le_card (push_star_subset G (target loc) sep.ok R x)

theorem reserve (R : Finset E) {p : ℕ} {d₀ loss β : ℝ}
    (h : Odd.Outside G p (stays loc) R d₀ loss β)
    (nonneg : 0 ≤ (1-β/2)*d₀) (small : d₀ - loss ≤ p) :
    Odd.Outside (A) p (Odd.untouched (block V C)) (R.map Function.Embedding.inl)
      d₀ loss β := by
  refine ⟨?_,?_,h.scale⟩
  · intro v hv
    obtain ⟨x,rfl⟩ := untouched_iff.mp hv
    rw [Odd.slack,degree_left]
    by_cases stay : loc x = none
    · simp only [stay,ite_true]
      exact (h.degree x ((mem_stays loc).mpr stay)).trans
        (add_le_add le_rfl (Nat.cast_le.mpr (marked_left G loc sep H R x stay)))
    · simp only [stay,ite_false,Nat.cast_zero,sub_zero]
      exact small.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · intro U out few
    have le := inverse_card loc out
    have gap := h.gap (inverse loc U) (inverse_sub loc out) (le.trans_lt few)
    refine le_trans ?_ (gap.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) nonneg))
    apply le_of_eq
    apply congrArg (fun n : ℕ => 2 * (n:ℝ))
    have eq := overlay_marked (push G (target loc) sep.ok) (blocks V H) R U
    refine Eq.trans ?_ (eq.trans ?_)
    · apply congrArg Finset.card
      ext a
      simp only [mem_inter,assemble]
    · rw [push_inside]
      apply congrArg Finset.card
      ext a
      simp only [mem_inter,Graph.inside,mem_filter,mem_univ,true_and,inverse]

theorem room {p : ℕ} {θ : ℝ} (tiny : θ ≤ 1/200) (i : I)
    (h : ∀ x ∈ stays loc, Odd.free G p θ (part loc i) x) :
    ∀ v ∈ Odd.untouched (block V C), Odd.free (A) p θ (block V C i) v := by
  intro v hv
  obtain ⟨x,rfl⟩ := untouched_iff.mp hv
  by_cases stay : loc x = none
  · rcases h x ((mem_stays loc).mpr stay) with slack | enough
    · left
      rw [Odd.slack,degree_left]
      simp only [stay,ite_true]
      exact slack
    · right
      refine enough.trans (Nat.cast_le.mpr ?_)
      rw [assemble,← (target_left loc x x).mpr ⟨stay,rfl⟩]
      have away := push_away G (target loc) sep.ok (block V C i) x
      refine le_trans ?_ (away.trans (overlay_left_away _ (blocks V H) _ _))
      apply le_of_eq
      apply congrArg Finset.card
      ext a
      simp only [Odd.away,Graph.mem_star,mem_filter,mem_univ,true_and,part]
  · left
    rw [Odd.slack,degree_left]
    simp only [stay,ite_false,Nat.cast_zero,sub_zero]
    have pn := Nat.cast_nonneg (α := ℝ) p
    linarith only [mul_le_mul_of_nonneg_right tiny pn,pn]

end
end MultiTotal.Attach
