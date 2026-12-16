import MultiMain.NextState

/-! Initial forbidden pairs for the stages. The first restoration
only adds neighbors through the edges joining different copies.
The full input graph already accounts for all horizontal pairs. -/

namespace MultiTotal.Stage

open Finset Graph Protect TotalColoring.Reserve TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I B : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {d N a k h : ℕ} [NeZero d] {θ η β : ℝ}

theorem first_neighbors (G : Graph V E) (C : Finset E) (q : V → ℕ)
    (low : ∀ x, q x ≤ d) (i : Copies d) (x : V) :
    let H := ((G.spanning C).restored (d := d) q).view univ
    ((H.neighborFinset (i,x)).filter fun z =>
      ¬ (i = z.1 ∧ (G.view univ).Adj x z.2)).card ≤ q x := by
  let J := joins (d := d) q
  let H := ((G.spanning C).restored (d := d) q).view univ
  have sub : ((H.neighborFinset (i,x)).filter fun z =>
      ¬ (i = z.1 ∧ (G.view univ).Adj x z.2)) ⊆ J.neighborFinset (i,x) := by
    intro z hz
    obtain ⟨hit,extra⟩ := mem_filter.mp hz
    obtain ⟨e,_,he⟩ := (H.mem_neighborFinset _ _).mp hit
    rcases e with ⟨j,e⟩ | b
    · change ((j,G.a e.val) = (i,x) ∧ (j,G.b e.val) = z) ∨
        ((j,G.a e.val) = z ∧ (j,G.b e.val) = (i,x)) at he
      exfalso
      apply extra
      refine ⟨?_,e.val,mem_univ _,?_⟩
      · rcases he with ⟨u,v⟩ | ⟨v,u⟩
        all_goals
          have h₁ : j = i := congrArg Prod.fst u
          have h₂ : j = z.1 := congrArg Prod.fst v
          exact h₁.symm.trans h₂
      · rcases he with ⟨u,v⟩ | ⟨u,v⟩
        · exact .inl ⟨congrArg Prod.snd u,congrArg Prod.snd v⟩
        · exact .inr ⟨congrArg Prod.snd u,congrArg Prod.snd v⟩
    · change (simpleNames J).Joins b (i,x) z at he
      apply (J.mem_neighborFinset _ _).mpr
      rcases he with ⟨u,v⟩ | ⟨v,u⟩
      · rw [← u,← v]
        exact simpleNames_adj J b
      · rw [← u,← v]
        exact (simpleNames_adj J b).symm
  refine (card_le_card sub).trans_eq ?_
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← simpleNames_deg]
  exact joins_deg q low i x

variable [DecidableEq V] {W R F : Finset E} {H L : Finset V} {S : I → Finset V}
    {f : V → ℕ} {A : ↥H → Finset E} {layout : PadLayout G B}

theorem first_history (deg : Degrees d a k h)
    (m : Restoration layout W R F H L S f d N h (θ*(4*share a)) η β A)
    (bound : ∀ x, G.deg x ≤ d+1) :
    History m.host (clone (Copies d) (G.view univ) ⊔ m.host.view univ) d 0 θ (4*share a) := by
  refine ⟨le_sup_right,?_⟩
  rintro ⟨i,x⟩
  let C := surviving W F A m.removed
  have low (y) : m.q y ≤ d := (Nat.le_add_left _ _).trans ((m.pruned.reg y).le.trans deg.hd)
  have cnt := envelope_degree (G.view univ) (G.view univ) (m.host.view univ)
    m.q le_rfl (first_neighbors G C m.q low) i x
  have start : (G.view univ).degree x ≤ d+1 := (Factor.view_degree G univ x).trans (bound x)
  have sub : m.q x ≤ Protect.edits G W C m.q x := Nat.le_add_left _ _
  have cap := (Nat.cast_le (α := ℝ) |>.mpr sub).trans (m.edits x)
  apply (Nat.cast_le.mpr (cnt.trans (Nat.add_le_add_right start _))).trans
  unfold changes
  push_cast
  rw [← mul_div_assoc] at cap
  linarith only [cap]

end
end MultiTotal.Stage
