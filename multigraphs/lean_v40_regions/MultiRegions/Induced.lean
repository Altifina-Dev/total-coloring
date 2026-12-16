import MultiRegions.Base
import MultiEntry.ReserveResult

/-! When a vertex set is the full preimage of a compressed test,
every name counted by the test has both endpoints in the surviving
set. This identifies the reserved induced counts with multiplicity. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem projected_count {V E X F W : Type} [Fintype F] [Fintype E]
    [DecidableEq E] [DecidableEq F] (G : Graph V E) (H : Graph X F)
    (T : Finset X) (v : V ↪ ↥T) (J : Graph W F) (f : X → W)
    (ha : ∀ e, J.a e = f (H.a e)) (hb : ∀ e, J.b e = f (H.b e))
    (Y : Finset ↥T) (U : Finset W)
    (hU : ∀ x : X, f x ∈ U ↔ ∃ a ∈ Y, a.val = x) (O : Finset F) :
    Factor.count (hostGraph G H T v) (select H T E O) Y =
      TotalColoring.Split.mass O (Factor.inSet J U) := by
  let R := J.inside U ∩ O
  have sub : R ⊆ kept H T := by
    intro e he
    obtain ⟨a,b⟩ := (mem_filter.mp (mem_inter.mp he).1).2
    rw [ha,hU] at a
    rw [hb,hU] at b
    obtain ⟨x,_,left⟩ := a
    obtain ⟨y,_,right⟩ := b
    exact (mem_kept H T e).mpr ⟨left ▸ x.property,right ▸ y.property⟩
  have endpoint (x : ↥T) : f x.val ∈ U ↔ x ∈ Y := by
    rw [hU]
    exact ⟨fun ⟨y,hy,eq⟩ => (show y = x from Subtype.ext eq) ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  have eq : (hostGraph G H T v).inside Y ∩ select H T E O =
      (univ.filter fun e : ↥(kept H T) => e.val ∈ R).map Function.Embedding.inl := by
    ext e
    cases e with
    | inr e => simp [select]
    | inl e =>
      simp only [mem_inter,mem_select,mem_map,mem_filter,mem_univ,true_and,
        Function.Embedding.inl_apply,Sum.inl.injEq,exists_eq_right]
      simp only [R,mem_inter,Graph.inside,mem_filter,mem_univ,true_and,ha,hb]
      exact and_congr (and_congr (endpoint ((hostGraph G H T v).a (.inl e))).symm
        (endpoint ((hostGraph G H T v).b (.inl e))).symm) Iff.rfl
  rw [Factor.count,eq,card_map,Factor.mass_card,Nat.cast_inj]
  refine card_bij (fun e _ => e.val) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ same => Subtype.ext same) ?_
  exact fun e he => ⟨⟨e,sub he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    [DecidableEq (G.padHost C.pads Q).EdgeType]

theorem induced (Y : Finset ↥(vertices C G N d)) (U : Finset (B.Point (C.Aux G N d)))
    (hU : ∀ x : V ⊕ C.Aux G N d, B.project x ∈ U ↔ ∃ a ∈ Y, a.val = x)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) :
    Factor.count (expanded C G Q) (reserved C G Q O) Y =
      TotalColoring.Split.mass O (Factor.inSet ((C.support G Q reg).graph B) U) :=
  projected_count G (activeGraph C G Q) (vertices C G N d) (orig C G N d)
    ((C.support G Q reg).graph B) B.project (fun _ => rfl) (fun _ => rfl) Y U hU O

end
end MultiTotal.Regions
