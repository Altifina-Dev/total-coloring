import MultiMain.Geometry
import MultiMain.Scope

/-! Deriving the test families, rather than assuming a family of
admissible tests. Each exceptional set is pulled back to original vertices. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N p : ℕ} {θ₁ η : ℝ}

structure Setting (G : Graph V E) (P : Parts I V) (Q : G.PadGraphs P N d)
    (X : K → Finset (G.PadVertex P N d)) (p : ℕ) (θ₁ η : ℝ) : Prop where
  geom : G.Geometry P N d θ₁ η
  reg : ∀ v, G.deg v = d
  mu : G.mu ≤ 2
  host : ∀ y, (G.padHost P Q).deg y = d
  xsize : ∀ j, (X j).card ≤ d
  xload : ∀ y, (univ.filter fun k => y ∈ X k).card ≤ d^p

variable {Q : G.PadGraphs P N d} {X : K → Finset (G.PadVertex P N d)}
    (s : Setting G P Q X p θ₁ η) (θ : ℝ)

def Setting.tests : FirstData G (ShortIndex P d) (G.PadVertex P N d) I K d N p θ θ₁ η where
  S := pieces P d
  high := high P d G θ
  low := hostNeighbors (G.padHost P Q) Function.Embedding.inl (low P d G θ)
  under := hostNeighbors (G.padHost P Q) Function.Embedding.inl (receivers P d)
  pad := P.part
  small := underPart P d
  X := fun k => originals Function.Embedding.inl (X k)
  reg := s.reg
  mu := s.mu
  sep := pieces_disjoint P d
  big i := (s.geom.ordinary i.val i.property.1 i.property.2).1
  size i := (s.geom.ordinary i.val i.property.1 i.property.2).2.1
  cut i := (s.geom.ordinary i.val i.property.1 i.property.2).2.2.1
  boundary i := (s.geom.ordinary i.val i.property.1 i.property.2).2.2.2
  out _ hx := high_out P d G θ hx
  low_size := hostNeighbors_size _ _ _ s.host
  low_load := hostNeighbors_load _ _ _ s.host
  away _ _ hx := low_out P d G θ (mem_filter.mp hx).1
  few _ _ hx := low_few P d G θ (mem_filter.mp hx).1
  under_size := hostNeighbors_size _ _ _ s.host
  under_load := hostNeighbors_load _ _ _ s.host
  inside _ _ hx := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp hx).1
    exact ⟨i,hi⟩
  dis := P.disjoint
  compat i j := by
    by_cases h : i = j.val
    · exact Or.inl (congrArg P.part h)
    · exact Or.inr (P.disjoint _ _ h)
  pad_size := s.geom.size
  pad_cut i hi := (s.geom.ordinary i hi.1 hi.2).2.2.1
  x_size k := (original_size _ _).trans (s.xsize k)
  x_load x := by
    apply (original_load Function.Embedding.inl X x).trans_le
    convert s.xload (.inl x) using 1
    apply congrArg Finset.card
    ext k
    simp

end
end MultiTotal.Protect
