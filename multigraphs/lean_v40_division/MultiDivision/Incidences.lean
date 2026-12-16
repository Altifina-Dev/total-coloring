import MultiDivision.Totals
import MultiGroup.Names

/-! Incidences on a specified set of names count both endpoints
if both belong to the part. Properness bounds each endpoint separately. -/

namespace MultiTotal.Graph.Painting

open Finset
open scoped Classical
noncomputable section

variable {V E C : Type} {G : Graph V E} (A : G.Painting C)
    (S : Finset V) (i : C) {D : Finset E}

theorem incidences_le (mono : ∀ e ∈ D, A.color e = i) :
    MultiTotal.Group.incidences G D S ≤ A.coverage S i := by
  rw [MultiTotal.Group.incidences,coverage,card_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases hit : A.hit i x
  · simp only [hit, ↓reduceIte]
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨de,ae⟩ := G.mem_star.mp he
    obtain ⟨df,af⟩ := G.mem_star.mp hf
    exact A.proper ae af ((mono e de).trans (mono f df).symm)
  · simp only [hit, ↓reduceIte]
    apply le_of_eq
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => ?_)
    obtain ⟨de,ae⟩ := G.mem_star.mp he
    exact hit ⟨e,ae,mono e de⟩

/-- It suffices to retain the names meeting the given part. -/
theorem incidences_eq (mono : ∀ e ∈ D, A.color e = i)
    (all : ∀ x ∈ S, ∀ e, G.Inc x e → A.color e = i → e ∈ D) :
    MultiTotal.Group.incidences G D S = A.coverage S i := by
  refine le_antisymm (A.incidences_le S i mono) ?_
  rw [MultiTotal.Group.incidences,coverage,card_filter]
  refine sum_le_sum fun x hx => ?_
  by_cases hit : A.hit i x
  · simp only [hit, ↓reduceIte]
    obtain ⟨e,he,eq⟩ := hit
    exact card_pos.mpr ⟨e,G.mem_star.mpr ⟨all x hx e he eq,he⟩⟩
  · simp only [hit, ↓reduceIte]
    exact Nat.zero_le _

theorem color_incidences [Fintype E] [DecidableEq C] :
    MultiTotal.Group.incidences G (univ.filter fun e => A.color e = i) S = A.coverage S i :=
  A.incidences_eq S i (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ eq => mem_filter.mpr ⟨mem_univ _,eq⟩)

theorem replaced (mono : ∀ e ∈ D, A.color e = i)
    {p d b s : ℕ} {γ η : ℝ} (size : S.card ≤ MultiTotal.Group.count b p s)
    (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (tiny : η ≤ γ^4/10^12)
    (pp : 0 < (p:ℝ)) (pal : γ*d ≤ p)
    (bb : (b:ℝ) ≤ 2*η*d^2) (ss : (s:ℝ) ≤ η*d) :
    (MultiTotal.Group.incidences G D S : ℝ) ≤ 1001 + 5000*Real.sqrt η*d/γ := by
  have cap : A.coverage S i ≤ S.card := card_filter_le S _
  exact (Nat.cast_le.mpr ((A.incidences_le S i mono).trans (cap.trans size))).trans
    (late_representatives gp gl en tiny pp pal bb ss)

end
end MultiTotal.Graph.Painting
