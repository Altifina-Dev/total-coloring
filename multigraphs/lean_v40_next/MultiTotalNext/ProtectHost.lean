import MultiTotalNext.PruneIncidence
import MultiTotalNext.PruneMove
import MultiTotalNext.ProtectFinal

/-! The last step in the protection argument. Here u is log²(d)/(θ γ₁).
The pruning data are supplied by Replacements.pruning. -/

namespace MultiTotal.Protect.Replacements

open Finset TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] {G : Graph V E}
    {W R F Z : Finset E} {H L : Finset V} {A : ↥H → Finset E}
    {k N d : ℕ} [NeZero d] {f : V → ℕ} {u β : ℝ} (h : Replacements G W R F H L A)

include h

omit [Fintype V] in
theorem movement (loss : ∀ x, lost G W F x ≤ f x)
    (fx : ∀ x, (f x:ℝ) ≤ 2*u)
    (arrive : ∀ x, (receipts G H L A x:ℝ) ≤ 64*u) (x : V) :
    ((G.star (incoming H A) x).card:ℝ) ≤ 64*u := by
  by_cases low : x ∈ L
  · simpa [receipts,low] using arrive x
  by_cases high : x ∈ H
  · have eq : (G.star (incoming H A) x).card = lost G W F x :=
      (congrArg card (h.high ⟨x,high⟩)).trans (h.choice ⟨x,high⟩).2
    rw [eq]
    have a : (lost G W F x:ℝ) ≤ f x := by exact_mod_cast loss x
    linarith [fx x, Nat.cast_nonneg (α := ℝ) (f x)]
  · have no : G.star (incoming H A) x = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨hit,inc⟩ := G.mem_star.mp he
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp hit
      exact high (((h.endpoint hy inc).resolve_right low).symm ▸ y.property)
    rw [no,card_empty,Nat.cast_zero]
    exact (Nat.cast_nonneg _).trans (arrive x)

variable [Fintype E]

theorem restore [Fintype I] (P : PruneData I G ((W \ F) ∪ incoming H A) Z k f)
    (reg : ∀ x, (G.star W x).card = k)
    (kd : k ≤ d) (mu : G.mu ≤ 2)
    (loss : ∀ x, lost G W F x ≤ f x)
    (up : 1 ≤ 2*u) (fx : ∀ x, (f x:ℝ) ≤ 2*u)
    (arrive : ∀ x, (receipts G H L A x:ℝ) ≤ 64*u)
    (small : 200*u ≤ β*k/6)
    (gap : ∀ S : Finset V, S.card ≤ N →
      2*(((G.spanning W).inside S).card:ℝ) ≤ (1-β/2)*k*S.card) :
    ∃ D ⊆ Z, ∃ T : Finset V, ∃ q : V → ℕ,
    let U := ((W \ F) ∪ incoming H A) \ D
    let J := (G.spanning U).restored (d := d) q
    P.Pruned D T q ∧ Disjoint U ((R \ incoming H A) ∪ F) ∧
      (∀ x, (edits G W U q x:ℝ) ≤ 200*u) ∧ (∀ v, J.deg v = k) ∧ J.mu ≤ 2 ∧
      ∀ S : Finset (Copies d × V), S.card ≤ N →
        2*((J.inside S).card:ℝ) ≤ (1-β/3)*k*S.card := by
  obtain ⟨D,hD,T,q,pr⟩ := P.prune
  let U := ((W \ F) ∪ incoming H A) \ D
  have sub : U ⊆ W ∪ incoming H A :=
    sdiff_subset.trans (union_subset_union sdiff_subset (Subset.refl _))
  have b (x : V) : ((G.star (incoming H A) x).card:ℝ) + q x ≤ 100*u := by
    have qx : (q x:ℝ) ≤ max 1 (f x:ℝ) := by exact_mod_cast pr.cap x
    have lim := qx.trans (max_le up (fx x))
    linarith only [lim,h.movement loss fx arrive x,up]
  obtain ⟨cost,r,m,g⟩ := restore_after_edits sub reg pr.reg kd mu b
    (by linarith only [small]) gap
  refine ⟨D,hD,T,q,pr,h.split.mono_left sdiff_subset,fun x => ?_,r,m,g⟩
  exact (cost x).trans_eq (by ring)

end
end MultiTotal.Protect.Replacements
