import TotalColoring.KempeParallel
import TotalColoring.KempeCountDef
import TotalColoring.KempeCounts

/-! Simultaneous changes in disjoint pairs never take a part's
counts outside the interval of its old counts. -/

namespace TotalColoring.Kempe.Pairs

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} {G : SimpleGraph V} {A : Classes G C}
    {parts : Finset (Finset V)} {pair : C ≃ I × Bool}
    (H : Pairs A parts pair) (f : H.Signal → Bool)

def altered := recolor A (action pair (H.choice f)) (H.compatible f)

theorem used_altered (i : I) (b : Bool) :
    used (H.altered f) (pair.symm (i,b)) =
      exchange (used A (pair.symm (i,b))) (used A (pair.symm (i,!b)))
        (fun x => H.choice f i x = true) := by
  funext x
  change used A ((action pair (H.choice f) x).symm (pair.symm (i,b))) x = _
  simp only [action, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, exchange]
  by_cases h : H.choice f i x = true
  · rw [ite_eq_left h, h]
    cases b <;> rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr h]
    cases b <;> rfl

variable (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)

include sep in
theorem interval {S : Finset V} (hs : S ∈ parts) (c : C) :
    ∃ a b, min (count A S a) (count A S b) ≤ count (H.altered f) S c ∧
      count (H.altered f) S c ≤ max (count A S a) (count A S b) := by
  obtain ⟨⟨i,b⟩, rfl⟩ := pair.symm.surjective c
  have same {x y} (h : (H i).R x y) :
      H.choice f i x = true ↔ H.choice f i y = true := by
    unfold choice
    rw [H.signal_eq ((chains_adj _ _ _ _ x y).mpr (.inr (.inr h)) : (H.graph i).Adj x y)]
  have ok := (H i).counts sep hs (fun x => H.choice f i x = true) same
  refine ⟨pair.symm (i,false), pair.symm (i,true), ?_⟩
  unfold count
  rw [H.used_altered]
  cases b
  · exact ok.left
  · exact ok.right

include sep in
theorem balanced (old : Balanced A parts) : Balanced (H.altered f) parts := by
  intro S hs a b
  obtain ⟨u, v, _, up⟩ := H.interval f sep hs a
  obtain ⟨r, s, low, _⟩ := H.interval f sep hs b
  have ur := old S hs u r
  have us := old S hs u s
  have vr := old S hs v r
  have vs := old S hs v s
  omega

end
end TotalColoring.Kempe.Pairs
