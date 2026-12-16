import MultiGroup.Light

/-! The representative chosen for each vertex keeps all copies of
its incidences together. The choice separates adjacent vertices in
the simple support. -/

namespace MultiTotal.Group

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C] {A : Finset V}
    {H : SimpleGraph V} [DecidableRel H.Adj] {b p : ℕ} {w : V → ℕ}

private theorem updated (x : V) (hx : x ∈ A) (f : V → C) (c y : C) :
    loadAt A w (Function.update f x c) y =
      (if c = y then w x else 0) + loadAt (A.erase x) w f y := by
  unfold loadAt
  rw [sum_filter, sum_filter]
  rw [← add_sum_erase A _ hx, Function.update_self]
  exact congrArg (_ + ·) (sum_congr rfl fun v hv => by
    rw [Function.update_of_ne (mem_erase.mp hv).1])

theorem assign (C : Type) [Fintype C] [DecidableEq C]
    (pp : 0 < (p:ℝ)) (sum : ∑ x ∈ A, w x ≤ b)
    (degree : ∀ x ∈ A, (w x : ℝ) ≤ p/200)
    (edges : (∑ x ∈ A, (A.filter (H.Adj x)).card) ≤ 2*b)
    (space : 200*(b:ℝ)/p + Real.sqrt (2*(b:ℝ)) < Fintype.card C) :
    ∃ f : V → C, (∀ c, (loadAt A w f c : ℝ) ≤ p/100) ∧
      ∀ x ∈ A, ∀ y ∈ A, H.Adj x y → f x ≠ f y := by
  have pos : (0 : ℝ) < Fintype.card C := lt_of_le_of_lt (by positivity) space
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp pos)
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with empty | live
    · subst A
      exact ⟨fun _ => z, by intro y; simp only [loadAt,filter_empty,sum_empty,Nat.cast_zero]; positivity, by simp⟩
    obtain ⟨x,hx,few⟩ := light_vertex live edges
    have sub := erase_subset x A
    have size : ∑ v ∈ A.erase x, w v ≤ b := (sum_le_sum_of_subset sub).trans sum
    have small : (∑ v ∈ A.erase x, ((A.erase x).filter (H.Adj v)).card) ≤ 2*b := by
      refine le_trans (sum_le_sum (fun v _ => card_le_card (filter_subset_filter (H.Adj v) sub))) ?_
      exact (sum_le_sum_of_subset sub).trans edges
    obtain ⟨f,load,proper⟩ := ih (A.erase x) (erase_ssubset hx) size
      (fun v hv => degree v (sub hv)) small
    obtain ⟨c,low,avoid⟩ := vacant f (A.filter (H.Adj x)) pp size few space
    refine ⟨Function.update f x c, ?_, ?_⟩
    · intro y
      rw [updated x hx, Nat.cast_add]
      by_cases eq : c = y
      · subst y
        rw [ite_eq_left rfl]
        linarith only [low, degree x hx]
      rw [ite_eq_right eq, Nat.cast_zero, zero_add]
      exact load y
    · intro u hu v hv edge
      by_cases ueq : u = x
      · subst u
        rw [Function.update_self,Function.update_of_ne edge.ne.symm]
        exact (avoid v (mem_filter.mpr ⟨hv,edge⟩)).symm
      by_cases veq : v = x
      · subst v
        rw [Function.update_of_ne ueq,Function.update_self]
        exact avoid u (mem_filter.mpr ⟨hu,edge.symm⟩)
      rw [Function.update_of_ne ueq,Function.update_of_ne veq]
      exact proper u (mem_erase.mpr ⟨ueq,hu⟩) v (mem_erase.mpr ⟨veq,hv⟩) edge

end
end MultiTotal.Group
