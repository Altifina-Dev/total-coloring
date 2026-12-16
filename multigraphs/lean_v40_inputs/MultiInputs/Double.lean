import MultiCopies.Join
import MultiEntry.Pair
import MultiIteration.Shores
import MultiSwitch.Stock

/-! Initial name, endpoint and multiplicity conditions on the doubled host. -/

namespace MultiTotal.Inputs

open Finset Division Layers
open scoped Classical

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {L Z : I → Finset V} {w : I → ℝ} {N : ℕ}

theorem double_inputs (T : Frame P C) (idx : V → Option (Fin p))
    (all : T.A = univ) (shore : Iteration.Shores T L Z w N) (mp : 0 < T.μ)
    (mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y).card ≤ T.μ)
    (tags : ∀ x y, T.tag x = T.tag y) :
    let T' := enlarge T (Entry.pair V) idx
    let P' := plan P (Entry.pair V) (fun _ => False) (artLab idx)
    let L' := fun ki : Bool × I => (L ki.2).map (put ki.1)
    let Z' := fun ki : Bool × I => (Z ki.2).map (put ki.1)
    (∀ x, ((graph G (Entry.pair V)).star (univ \ T'.A) x).card ≤ 1) ∧
    (∀ x y, Switch.pair L' Z' x y → x ∈ T'.pad ∧ y ∈ T'.pad ∧ T'.tag x = T'.tag y) ∧
    (∀ x ∈ P'.X ∪ P'.W, ∀ y ∈ P'.X ∪ P'.W,
      ((graph G (Entry.pair V)).bundle x y).card ≤ T'.μ) := by
  intro T' P' L' Z'
  refine ⟨?_,?_,?_⟩
  · have eq : univ \ T'.A = vertical (K := Bool) E (univ : Finset V) := by
      change univ \ copies Bool V T.A = _
      rw [all]
      ext e
      rcases e with ⟨k,e⟩ | x <;> simp
    rintro ⟨k,x⟩
    rw [eq,star_vertical,vertical,card_disjSum,card_empty,zero_add,Entry.pair_star]
    simp
  · rintro ⟨k,x⟩ ⟨l,y⟩ ⟨⟨u,i⟩,h⟩
    simp only [L',Z',mem_map_put] at h
    rcases h with ⟨⟨a,hx⟩,⟨b,hy⟩⟩ | ⟨⟨b,hy⟩,⟨a,hx⟩⟩
    · exact ⟨mem_product.mpr ⟨mem_univ _,shore.left i hx⟩,
        mem_product.mpr ⟨mem_univ _,shore.right i hy⟩,Prod.ext (a.trans b.symm) (tags x y)⟩
    · exact ⟨mem_product.mpr ⟨mem_univ _,shore.right i hx⟩,
        mem_product.mpr ⟨mem_univ _,shore.left i hy⟩,Prod.ext (a.trans b.symm) (tags x y)⟩
  · have point (x : Bool × V) (hx : x ∈ P'.X ∪ P'.W) : x.2 ∈ P.X ∪ P.W := by
      rcases x with ⟨k,x⟩
      simpa only [P',mem_union,plan_X,plan_W] using hx
    have full : active Bool (univ : Finset E) (univ : Finset V) = univ := by
      ext e
      rcases e with ⟨k,e⟩ | x <;> simp
    intro x hx y hy
    have bound := active_mult G (Entry.pair V) univ univ (P.X ∪ P.W) T.μ
      (fun r hr s hs => by rw [inter_univ]; exact mult r hr s hs)
      (Entry.pair_cross univ) (fun r s => (Entry.pair_mult univ r s).trans mp)
      x (point x hx) y (point y hy)
    rw [full,inter_univ] at bound
    exact bound

end MultiTotal.Inputs
