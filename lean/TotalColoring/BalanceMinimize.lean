import TotalColoring.BalancePart
import TotalColoring.BalanceChains
import TotalColoring.BalancePair

/-! First balance individual parts. Minimize the quadratic
potential of the signed counts among all colorings already
balanced on individual parts. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] {G : SimpleGraph V} (A : Classes G C)
    {fine coarse : Finset (Finset V)} {flip : V → Prop}
    (grp : Grouping fine coarse flip)

include grp

theorem adjust_score (full : A.covers) (good : Balanced A fine)
    {S : Finset V} (hs : S ∈ coarse) (a b : C) (less : score A flip S b < score A flip S a) :
    ∃ B : Classes G C, B.covers ∧ Balanced B fine ∧
      Adjustment (fun M (i : coarse) => score M flip i.val) A B a b ∧
      score B flip S a < score A flip S a := by
  obtain ⟨D⟩ := double_pair grp (used A a) (used A b)
  obtain ⟨x, hx, ax, bx, no⟩ := D.outer.exists_unmatched grp.cores hs less
  let J := trails A a b D.outer
  let c := J.connectedComponentMk x
  let t (y : V) := J.connectedComponentMk y = c
  have same {u v : V} (adj : J.Adj u v) : t u ↔ t v := by
    unfold t
    rw [SimpleGraph.ConnectedComponent.sound adj.reachable]
  have paired {u v : V} (h : D.outer.R u v) : t u ↔ t v := same (Or.inr (Or.inr h))
  obtain ⟨B, covered, left, right, other⟩ := single_recolor A full a b t
    (fun h => same (h.imp_right Or.inl))
  have counts (i : coarse) := D.outer.counts grp.cores i.property t paired
  have two (i : coarse) : (D.outer.loose t i.val).card ≤ 2 :=
    trail_loose_le A a b D.outer c i.val
  refine ⟨B, covered, D.balanced grp t paired left right other good, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i e ea eb
    dsimp only [score]
    rw [other e ea eb]
  · intro i
    dsimp only [score]
    rw [left, right, signed_exchange, signed_exchange]
    exact (counts i).total
  · intro i
    dsimp only [score]
    rw [left, signed_exchange]
    exact (counts i).left
  · intro i
    dsimp only [score]
    rw [left, signed_exchange]
    exact ⟨(counts i).loss.trans (Nat.add_le_add_left (two i) _),
      (counts i).gain.trans (Nat.add_le_add_left (two i) _)⟩
  · rw [score, left, signed_exchange]
    exact D.outer.decreases grp.cores hs t paired hx ax bx no rfl

theorem smooth [Fintype C] (full : A.covers) :
    ∃ B : Classes G C, B.covers ∧ Smooth B fine coarse flip := by
  obtain ⟨B, cover, good⟩ := exists_balanced A full fine grp.parts
  let Ω := {B : Classes G C // B.covers ∧ Balanced B fine}
  let _ : Nonempty Ω := ⟨⟨B, cover, good⟩⟩
  let h (z : Ω) (i : coarse) := score z.val flip i.val
  have move (z : Ω) (i : coarse) (a b : C) (gap : h z i b + 3 ≤ h z i a) :
      ∃ z', Adjustment h z z' a b ∧ h z' i a < h z i a := by
    have less : h z i b < h z i a := by omega
    obtain ⟨E, ok, bal, adj, dec⟩ :=
      adjust_score z.val grp z.property.1 z.property.2 i.property a b less
    exact ⟨⟨E, ok, bal⟩, ⟨adj.fixed, adj.total, adj.between, adj.change⟩, dec⟩
  obtain ⟨z, ok⟩ := balance h move
  exact ⟨z.val, z.property.1, z.property.2, fun S hs => ok ⟨S, hs⟩⟩

end
end TotalColoring.Kempe
