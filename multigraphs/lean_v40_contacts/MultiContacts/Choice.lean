import MultiContacts.Pick

/-! Record the index and both parts of each selection, using
the same decidable equality as on the original vertex set. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I U K : Type} [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    [DecidableEq V] {P : Parts I V} {d : ℕ} {t θ : ℝ} {small : I → Prop}

theorem Pick.few {i : I} (h : Pick G P t small d θ i) (x : V) (hx : P.exterior x) :
    G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ/2)*d := by
  refine le_trans (le_of_eq ?_) (h.2.2 x hx).le
  apply congrArg (fun S => G.edgeTo S x)
  ext a
  simp only [mem_union]

structure Family (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (v : V ↪ U) (t : ℝ) (small : I → Prop) (d : ℕ) (θ : ℝ)
    (W : K → Finset U) (i : K → I) : Prop where
  apart : Pairwise fun j l => Disjoint (W j) (W l)
  picked : ∀ l, Pick G P t small d θ (i l)
  part : ∀ l, W l = (P.part (i l) ∪ P.part (P.opposite (i l))).map v
  covers : ∀ a, Pick G P t small d θ a → ∃ l, W l = (P.part a ∪ P.part (P.opposite a)).map v

theorem family [Fintype I] (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (v : V ↪ U) (t : ℝ) (small : I → Prop) (d : ℕ) (θ : ℝ) :
    ∃ (K : Type) (_ : Fintype K) (W : K → Finset U) (i : K → I), Family G P v t small d θ W i := by
  obtain ⟨K,inst,W,apart,parts,all⟩ := picks G P t v d small θ
  choose i ok using parts
  refine ⟨K,inst,W,i,apart,fun l => (ok l).1,?_,?_⟩
  · intro l
    refine (ok l).2.trans ?_
    apply congrArg (Finset.map v)
    ext x
    simp only [mem_union]
  · intro a ha
    obtain ⟨l,hl⟩ := all a ha
    refine ⟨l,hl.trans ?_⟩
    apply congrArg (Finset.map v)
    ext x
    simp only [mem_union]

end
end MultiTotal.Contacts
