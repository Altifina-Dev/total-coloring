import MultiMain.Classes
import MultiMain.DoubleInput
import MultiMain.OddProject

/-! Drop the joins of the initial parity construction. A color lost
at a vertex is charged only if its joining edge survived. A complete
set of named matchings is assigned after this final restriction. -/

namespace MultiTotal.Stage

open Finset Graph Factor TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {C F : Finset (DoubleEdge V E)}
    {T : Finset (Finset V)} {L Z : I → Finset V} {a : I → ℝ}
    {d N r n : ℕ} {γ : ℝ} {q : V × Bool → ℕ}

theorem Classes.one_layer
    (h : Classes (doubleHost G) C F (both T)
      (fun z : Bool × I => L z.2 ×ˢ {z.1})
      (fun z => Z z.2 ×ˢ {z.1}) (fun z => a z.2) q d N r γ) (i : Bool) :
    ∃ l : V → ℕ, (∀ x, l x ≤ 1) ∧ (∀ x, Sum.inr x ∉ C → l x = 0) ∧
      Classes G (layerPart C i) (layerPart F i) T L Z a (fun x => q (x,i) + l x) d N r γ := by
  obtain ⟨avoid,Y,n,M,b,w,sub,singles,positive,steps,out,cost,_⟩ := h
  obtain ⟨U,l,thin,pairs,load,loss⟩ := restrict_odd G C i out.thin out.pairs out.load
  let T' := T ∪ univ.image (fun x : V => ({x} : Finset V))
  have lift (S : Finset V) (hs : S ∈ T') : S ×ˢ {i} ∈ Y := by
    rcases mem_union.mp hs with old | new
    · exact sub (mem_both old i)
    obtain ⟨x,_,rfl⟩ := mem_image.mp new
    simpa using singles (x,i)
  let b' (x : V) := b (x,i)
  let w' (x : V) := w (x,i) + l x
  have result : FirstOutput (G.spanning (layerPart C i)) (G.view univ) T' L Z a U b' w' d N n γ := by
    refine ⟨thin,pairs,load,?_,?_,?_,?_⟩
    · intro x
      rw [(loss x).1]
      unfold b' w'
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right (out.paid (x,i)) _
    · intro S hs
      have net (x : V) : (requests U x : ℝ) - ((b' x + w' x : ℕ) : ℝ) =
          (requests M (x,i) : ℝ) - ((b (x,i) + w (x,i) : ℕ) : ℝ) := by
        unfold b' w'
        rw [(loss x).1,← Nat.add_assoc,Nat.cast_add,Nat.cast_add,add_sub_add_right_eq_sub]
      rw [sum_congr rfl (fun x _ => net x)]
      simpa only [sum_product,sum_singleton,card_product,card_singleton,mul_one] using
        out.near _ (lift S hs)
    · intro S hs
      simpa only [b',sum_product,sum_singleton,card_product,card_singleton,mul_one] using
        out.test _ (lift S hs)
    · intro k
      have eq : L k ×ˢ {i} ∪ Z k ×ˢ {i} = (L k ∪ Z k) ×ˢ {i} := by
        ext
        simp only [mem_union,mem_product,or_and_right]
      simpa only [b',eq,sum_product,sum_singleton] using out.block (i,k)
  refine ⟨l,fun x => (loss x).2.1,fun x => (loss x).2.2,?_,T',n,U,b',w',
    subset_union_left,fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x)),
    positive,steps,result,fun x => Nat.add_le_add_right (cost (x,i)) _,
    realize result.thin result.pairs result.load⟩
  exact disjoint_left.mpr fun _ hc hf => disjoint_left.mp avoid (mem_filter.mp hc).2 (mem_filter.mp hf).2

end
end MultiTotal.Stage
