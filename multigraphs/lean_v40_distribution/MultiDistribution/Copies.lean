import MultiDistribution.Layer
import MultiDistribution.Reduce

/-!
Within one copy omit the artificial edges, leaving H. A cheap
odd set, after the reduction to whole groups, would have a cheap
odd part in one copy. Its regular vertices must all be exterior.
-/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical
noncomputable section

variable {V E I C : Type} {G : Graph V E} (P : Layer G I)

structure Copies (P : Layer G I) (C : Type) where
  tag : V → C
  H : Finset E
  pad : Finset V
  virt : Finset E
  ε : ℝ

variable {P} [Fintype E] [DecidableEq E] [DecidableEq V]

structure Copies.Valid (Q : Copies P C) : Prop where
  sub : Q.H ⊆ P.F
  same : ∀ i, ∀ x ∈ P.B i, ∀ y ∈ P.B i, Q.tag x = Q.tag y
  internal : ∀ e ∈ Q.H, Q.tag (G.a e) = Q.tag (G.b e)
  en : 0 ≤ Q.ε
  small : Q.ε ≤ P.g/2
  loss : 2*Q.ε/P.g ≤ P.δ
  removed : ∀ x ∈ P.M, ((G.star (P.F \ Q.H) x).card:ℝ) ≤ Q.ε * P.k
  regular : Q.pad ⊆ P.M
  virtual : Q.virt ⊆ P.F
  ends : ∀ e ∈ Q.virt, G.a e ∈ Q.pad ∧ G.b e ∈ Q.pad
  degree : ∀ x ∈ Q.pad, 1 - P.δ/2 ≤ P.r * (G.star Q.virt x).card
  sparse : ∀ T ⊆ Q.pad, T.card ≤ P.n → 2 * P.r * (G.inside T ∩ Q.virt).card ≤ 0.1 * T.card

variable (Q : Copies P C)

structure Obstruction (m : V → ℝ) (S : Finset V) : Prop where
  odd : Odd S.card
  whole : Whole P.B S
  grouped : ∃ i, P.B i ⊆ S
  copy : ∀ x ∈ S, ∀ y ∈ S, Q.tag x = Q.tag y
  outside : Disjoint S Q.pad
  cheap : P.r * (G.boundary S ∩ Q.H).card + (∑ x ∈ S, m x) < 1

end
end MultiTotal.Distribution.Layer
