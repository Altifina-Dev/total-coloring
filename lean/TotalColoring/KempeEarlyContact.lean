import TotalColoring.LateComplete
import TotalColoring.KempeRestrict

/-! Every exterior vertex painted with an early color is counted
among the free sites of its early class. The same comparison holds
after removing auxiliary edges away from exterior vertices. -/

namespace TotalColoring.Oriented.System

open Finset
open scoped Classical

variable {Z V C E : Type} [DecidableEq C] [DecidableEq E] {L : SimpleGraph V}
    {X : Finset Z} {S : Finset V} (M : Classes L C) (j : Z ↪ V)
    (incl : ∀ x ∈ X, j x ∈ S)

include incl

private theorem early_weight_of_free (f : ↥X → C ⊕ E) (weight : V → ℝ)
    (nn : ∀ x, 0 ≤ weight x) (θ : ℝ) (c : C)
    (avail : ∀ x : X, f x = .inl c → M.free c (j x.val)) :
    (∑ x : X, if f x = .inl c then (if weight (j x.val) ≤ θ then weight (j x.val) else 0)
      else 0) ≤ ∑ v ∈ S.filter (M.free c), if weight v ≤ θ then weight v else 0 := by
  let e : ↥X ↪ V := (Function.Embedding.subtype _).trans j
  let U := univ.filter (fun x : X => f x = .inl c)
  let light (v : V) := if weight v ≤ θ then weight v else 0
  have sub : U.map e ⊆ S.filter (M.free c) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    exact mem_filter.mpr ⟨incl x.val x.property, avail x (mem_filter.mp hx).2⟩
  have positive (v : V) : 0 ≤ light v := by
    unfold light
    split
    · exact nn v
    · exact le_rfl
  rw [← sum_filter]
  exact (sum_map U e light).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => positive v))

theorem Classes.early_paint_weight (A : Classes M.remainder E) (f : ↥X → C ⊕ E)
    (valid : ∀ x, (M.join A).free (f x) (j x.val))
    (weight : V → ℝ) (nn : ∀ x, 0 ≤ weight x) (θ : ℝ) (c : C) :
    (∑ x : X, if f x = .inl c then (if weight (j x.val) ≤ θ then weight (j x.val) else 0)
      else 0) ≤ ∑ v ∈ S.filter (M.free c), if weight v ≤ θ then weight v else 0 := by
  refine early_weight_of_free M j incl f weight nn θ c ?_
  intro x hx
  exact (M.join_free_inl A c _).mp (hx ▸ valid x)

theorem Classes.early_paint_trim (K : SimpleGraph V)
    (same : ∀ x ∈ X, ∀ y, L.Adj (j x) y → K.Adj (j x) y)
    (A : Classes (M.restrict K).remainder E) (f : ↥X → C ⊕ E)
    (valid : ∀ x, ((M.restrict K).join A).free (f x) (j x.val))
    (weight : V → ℝ) (nn : ∀ x, 0 ≤ weight x) (θ : ℝ) (c : C) :
    (∑ x : X, if f x = .inl c then (if weight (j x.val) ≤ θ then weight (j x.val) else 0)
      else 0) ≤ ∑ v ∈ S.filter (M.free c), if weight v ≤ θ then weight v else 0 := by
  refine early_weight_of_free M j incl f weight nn θ c ?_
  intro x hx
  apply (M.restrict_free K _ (same x.val x.property) c).mp
  exact ((M.restrict K).join_free_inl A c _).mp (hx ▸ valid x)

end TotalColoring.Oriented.System
