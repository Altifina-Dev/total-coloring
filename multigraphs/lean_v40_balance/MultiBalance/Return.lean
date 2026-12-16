import MultiBalance.StripGeometry

/-! No freshly added edge survives the removal of the auxiliary
vertices of paired blocks. The remaining names embed in the
original host, preserving both endpoints and avoiding the reserve
and the protected edges. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    (U : Fin r → Finset (↥C ⊕ J.edgeSet))

theorem strip_old (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
      (side G P N d true) (side G P N d false) x y)
    (e : ↥(strip G P Q C J U)) : ∃ t : ↥C, e.val = Sum.inl t := by
  obtain ⟨e,he⟩ := e
  rcases e with t | z
  · exact ⟨t,rfl⟩
  obtain ⟨_,a,b⟩ := (mem_strip G P Q C J U).mp he
  obtain ⟨i,h⟩ := (safe _ _ (simpleNames_adj J z)).2
  rcases h with ⟨_,hb⟩ | ⟨_,ha⟩
  · exact (short_deleted G P i.property hb b).elim
  · exact (short_deleted G P i.property ha a).elim

theorem original_names (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
      (side G P N d true) (side G P N d false) x y)
    {R F : Finset (G.padHost P Q).EdgeType} (avoid : Disjoint C (R ∪ F)) :
    ∃ back : ↥(strip G P Q C J U) ↪ (G.padHost P Q).EdgeType, ∀ e,
      back e ∈ C ∧ back e ∉ R ∪ F ∧
      (G.padHost P Q).a (back e) = (stripped G P Q C J U).a e ∧
      (G.padHost P Q).b (back e) = (stripped G P Q C J U).b e ∧
      keepVertex G P ((G.padHost P Q).a (back e)) ∧
      keepVertex G P ((G.padHost P Q).b (back e)) := by
  choose t ht using strip_old G P Q C J U safe
  have inj : Function.Injective (fun e => (t e).val) := by
    intro e f eq
    have same : t e = t f := Subtype.ext eq
    exact Subtype.ext ((ht e).trans (same ▸ (ht f).symm))
  refine ⟨⟨fun e => (t e).val,inj⟩,?_⟩
  intro e
  have a : (G.padHost P Q).a (t e).val = (onHost G P Q C J).a e.val := by rw [ht]; rfl
  have b : (G.padHost P Q).b (t e).val = (onHost G P Q C J).b e.val := by rw [ht]; rfl
  obtain ⟨_,s,k⟩ := (mem_strip G P Q C J U).mp e.property
  exact ⟨(t e).property,disjoint_left.mp avoid (t e).property,a,b,a.symm ▸ s,b.symm ▸ k⟩

end
end MultiTotal.Stage
