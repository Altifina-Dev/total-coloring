import MultiTotalNext.ProtectRestore
import MultiTotalNext.RoundSpanning

/-! Regularity, edit counts and the density gap after the virtual deletions.
Here U is the surviving working set in one copy. We charge every new
incidence, including artificial edges. Equal degrees imply that precisely
as many old incidences were deleted. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {U W B : Finset E} {k N d : ℕ} [NeZero d] {q : V → ℕ} {β w : ℝ}

omit [Fintype V] in
theorem gap_insert (sub : U ⊆ W ∪ B)
    (bound : ∀ x, ((G.star B x).card : ℝ) ≤ w)
    (gap : ∀ S : Finset V, S.card ≤ N →
      2*(((G.spanning W).inside S).card:ℝ) ≤ (1-β/2)*k*S.card)
    (S : Finset V) (sm : S.card ≤ N) :
    2*(((G.spanning U).inside S).card:ℝ) ≤ ((1-β/2)*k+w)*S.card := by
  have count : ((G.spanning U).inside S).card ≤
      ((G.spanning W).inside S).card + ((G.spanning B).inside S).card := by
    simp only [Graph.spanning_inside]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro e he
    obtain ⟨hit,hu⟩ := mem_inter.mp he
    rcases mem_union.mp (sub hu) with hw | hb
    · exact mem_union_left _ (mem_inter.mpr ⟨hit,hw⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hit,hb⟩)
  have cost : 2*(((G.spanning B).inside S).card:ℝ) ≤ w*S.card := by
    calc
      _ ≤ ∑ v ∈ S, ((G.spanning B).deg v:ℝ) := by
        rw [← Nat.cast_sum, Graph.sum_inside,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ ∑ _v ∈ S, w := sum_le_sum fun v _ => by
        rw [Graph.spanning_deg]
        exact bound _
      _ = _ := by simp [mul_comm]
  rw [add_mul]
  have c := Nat.cast_le (α := ℝ) |>.mpr count
  rw [Nat.cast_add] at c
  linarith only [c,cost,gap S sm]

def edits (G : Graph V E) (W U : Finset E) (q : V → ℕ) (x : V) :=
  (G.star (W \ U) x).card + (G.star (U \ W) x).card + q x

omit [Fintype V] [Fintype E] in
theorem edit_count (sub : U ⊆ W ∪ B) (reg : ∀ x, (G.star W x).card = k)
    (rest : ∀ x, (G.star U x).card + q x = k) (x : V) :
    edits G W U q x ≤ 2*((G.star B x).card + q x) := by
  have part (A C : Finset E) : (G.star (A \ C) x).card + (G.star (A ∩ C) x).card =
      (G.star A x).card := by
    have a : G.star (A \ C) x = G.star A x \ G.star C x := by ext; simp; tauto
    have b : G.star (A ∩ C) x = G.star A x ∩ G.star C x := by ext; simp; tauto
    rw [a,b,add_comm,card_inter_add_card_sdiff]
  have b : G.star (U \ W) x ⊆ G.star B x := by
    intro e he
    obtain ⟨h,inc⟩ := G.mem_star.mp he
    obtain ⟨hu,hw⟩ := mem_sdiff.mp h
    exact G.mem_star.mpr ⟨(mem_union.mp (sub hu)).resolve_left hw,inc⟩
  have p := part W U
  have r := part U W
  rw [inter_comm U W] at r
  have := card_le_card b
  specialize reg x
  specialize rest x
  unfold edits
  omega

theorem restore_after_edits (sub : U ⊆ W ∪ B)
    (reg : ∀ x, (G.star W x).card = k)
    (rest : ∀ x, (G.star U x).card + q x = k)
    (kd : k ≤ d) (mu : G.mu ≤ 2)
    (bound : ∀ x, ((G.star B x).card:ℝ) + q x ≤ w)
    (small : 2*w ≤ β*k/6)
    (gap : ∀ S : Finset V, S.card ≤ N →
      2*(((G.spanning W).inside S).card:ℝ) ≤ (1-β/2)*k*S.card) :
    let H := (G.spanning U).restored (d := d) q
    (∀ x, (edits G W U q x:ℝ) ≤ 2*w) ∧ (∀ v, H.deg v = k) ∧ H.mu ≤ 2 ∧
      ∀ S : Finset (Copies d × V), S.card ≤ N → 2*((H.inside S).card:ℝ) ≤ (1-β/3)*k*S.card := by
  refine ⟨?_,Graph.restore_regular _ q (fun x => ?_) (fun x => ?_)
    ((G.spanning_mu U).trans mu) (fun x => ?_) small
    (gap_insert sub (fun x => ?_) gap)⟩
  · intro x
    have b := edit_count sub reg rest x
    have br : (edits G W U q x : ℝ) ≤ 2*((G.star B x).card + (q x:ℝ)) := by exact_mod_cast b
    exact br.trans (mul_le_mul_of_nonneg_left (bound x) (by norm_num))
  · have := rest x
    omega
  · rw [Graph.spanning_deg]
    exact rest x
  · exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (bound x)
  · exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (bound x)

end
end MultiTotal.Protect
