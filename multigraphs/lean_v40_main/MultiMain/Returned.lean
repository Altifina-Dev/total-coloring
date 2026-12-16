import MultiMain.ParityRun
import MultiMain.OddCosts

/-! All colors on one original copy. In odd degree the extra losses
are supported on the exceptional vertices of the two initial
matchings. The reserve and replacement choices use that same copy. -/

namespace MultiTotal.Protect.Prior

open Finset Factor Stage TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E C I B J U K O : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {X' Z : C → Type} [∀ i, Fintype (X' i)] [∀ i, Fintype (Z i)] {τ : ℝ}
    {G : Graph V E} {emb : ∀ i, (X' i ⊕ Z i) ↪ V} {lab : V → E → PadClasses.Label τ}
    {d N j r : ℕ} [NeZero d] {β θ θ₁ γ η : ℝ} {s : Prior G emb lab N d j β}
    {F : Finset E} {H L : Finset V} {S : I → Finset V} {f : V → ℕ}
    {D : PadLayout G B} {Y : J → Finset V} {P : U → Finset V}
    {X : K → Finset V} {paired : U → Prop} {A : Bool → ↥H → Finset E}
    {T : Finset (Finset V)} {M Q : O → Finset V} {a : O → ℝ}

theorem Staged.original (ok : s.Staged F H L S f θ θ₁ γ η D Y P X paired A T M Q a r)
    (i : Bool) :
    ∃ (C₀ : Finset E) (q l : V → ℕ),
      Bounds q d N θ θ₁ γ η Y P X paired ∧
      (∀ x, (q x : ℝ) ≤ 200 * ((Real.log d)^2 / (θ*γ))) ∧ (∀ x, l x ≤ 1) ∧
      ((∀ x, l x = 0) ∨ ∃ A' B' Y', G.PadDeletion emb N d A' B' Y' ∧ ∀ x, x ∉ Y' → l x = 0) ∧
      Classes G C₀ ((s.reserve i \ incoming H (A i)) ∪ F)
        T M Q a (fun x => q x + l x) d N r γ := by
  cases s with
  | even _ R W _ _ _ _ =>
    obtain ⟨eq,m,bounds,out⟩ := ok
    refine ⟨surviving W F (A false) m.removed,m.q,fun _ => 0,bounds,?_,
      fun _ => Nat.zero_le _,.inl (fun _ => rfl),?_⟩
    · intro x
      exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (m.edits x)
    · rw [eq i]
      exact out
  | odd _ A' B' Y' R W _ _ del _ _ _ full _ =>
    obtain ⟨_,m,bounds,out⟩ := ok
    obtain ⟨l,one,support,cols⟩ := out.one_layer i
    let W₀ := surviving W (layerEdges (fun _ => F)) (layerMoves A) m.removed
    refine ⟨layerPart W₀ i,fun x => m.q (x,i),l,bounds i,?_,one,
      .inr ⟨A',B',Y',del,?_⟩,?_⟩
    · intro x
      exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (m.edits (x,i))
    · intro x hx
      apply support x
      intro hx'
      have hit : Sum.inr x ∈ W ∨ Sum.inr x ∈ incoming (H ×ˢ univ) (layerMoves A) := by
        simp only [surviving,mem_sdiff,mem_union] at hx'
        tauto
      rcases hit with h | h
      · have := full.start h
        simp [layers,hx] at this
      · rw [incoming_layerMoves] at h
        exact join_notMem_layerEdges _ _ h
    · have eq : layerPart ((R \ incoming (H ×ˢ univ) (layerMoves A)) ∪
          layerEdges (fun _ => F)) i = (layerPart R i \ incoming H (A i)) ∪ F := by
        rw [incoming_layerMoves]
        ext e
        simp [layerPart]
      rw [eq] at cols
      exact cols

end
end MultiTotal.Protect.Prior
