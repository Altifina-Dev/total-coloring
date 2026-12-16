import MultiMain.ImbalanceDS
import MultiMain.StageNames
import TotalColoring.RestoreClone

/-! Side conditions inherited by a copy when the remaining original
names shrink. Boundary sets may include every nonvirtual name. -/

namespace MultiTotal.Stage

open Finset
open scoped Classical

structure Pads {V E I : Type} (G : Graph V E) (D : Finset E) (T : Finset (Finset V))
    (B : I → Finset E) (L Z : I → Finset V) (a : I → ℝ) (d N : ℕ) : Prop where
  left : ∀ i, L i ∈ T
  right : ∀ i, Z i ∈ T
  sepL : Pairwise fun i j => Disjoint (L i) (L j)
  sepZ : Pairwise fun i j => Disjoint (Z i) (Z j)
  sep : ∀ i j, Disjoint (L i) (Z j)
  order : ∀ i, (Z i).card ≤ (L i).card
  offset : ∀ i, ((L i).card:ℝ) - (Z i).card ≤ a i * d + 2
  size : ∀ i, 900*N*d ≤ (Z i).card
  cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star D z, G.other z e ∈ L i
  simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star D z)
  opposite : ∀ i, Opposite G D (B i) (L i) (Z i)

end MultiTotal.Stage
