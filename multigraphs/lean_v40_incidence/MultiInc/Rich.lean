import MultiInc.Shore

/-! Lift surviving edges into the physical edge set of a merged painting. -/

namespace MultiTotal.Bits

open Finset Graph Trade
open scoped Classical
noncomputable section

variable {V E C L : Type} [DecidableEq C] [DecidableEq L] [Fintype L]
    {G : Graph V E} {R D : Finset E} {U : C → Finset E}
    {H : SimpleGraph V} [DecidableRel H.Adj] {d p : ℕ} {θ ν t : ℝ}
    {O : Finset V} {W : Finset (Finset V)} {paint : V → Option C}
    {M : (G.spanning D).Painting L} {A : (G.spanning R).Painting (C ⊕ L)}
    {f : ↥O → C ⊕ L} {S : Finset V} {x : V}

theorem Joined.rich (h : Joined G R D U H d θ ν O W paint M A f) (sub : D ⊆ R)
    (many : 5000*t*p ≤ (((G.star D x).filter fun e => G.other x e ∈ S).card:ℝ)) :
    Trade.rich A S x p t := by
  let T := (G.star D x).filter fun e => G.other x e ∈ S
  have inside (e : T) : e.val ∈ D :=
    (G.mem_star.mp (mem_filter.mp e.property).1).1
  let names : ↥T ↪ ↥R :=
    ⟨fun e => ⟨e.val,sub (inside e)⟩,fun a b eq => Subtype.ext (congrArg (fun e : ↥R => e.val) eq)⟩
  refine ⟨univ.map names,?_,?_⟩
  · rw [card_map,card_univ,Fintype.card_coe]
    exact many
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  obtain ⟨star,other⟩ := mem_filter.mp a.property
  refine ⟨(G.mem_star.mp star).2,?_,G.other x a.val,other,?_⟩
  · rw [(h.late (names a) (M.color ⟨a.val,inside a⟩)).mpr ⟨inside a,rfl⟩]
    exact in_late _
  · change G.Inc (G.other x a.val) a.val
    unfold Graph.other
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end
end MultiTotal.Bits
