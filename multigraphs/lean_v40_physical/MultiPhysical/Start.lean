import MultiPhysical.Near
import MultiPhysical.Link
import MultiPhysical.Live
import MultiPhysical.Zones
import MultiPhysical.Tests
import MultiExpand.Initial

/-! Initial data obtained from the matchings in Proposition 14.3.
All tests and incidences below refer to a single painting. -/

namespace MultiTotal.Physical

open Finset Graph GroupBalance Walk TotalColoring.Host
open scoped Classical
noncomputable section

structure Start {V E W F I Z : Type} [Fintype W] [Fintype Z] [Fintype E]
    [DecidableEq W] [DecidableEq E] {M : Graph W F} {r : ℕ}
    (G : Graph V E) (R : Finset E) (S : Finset V)
    (f : V → W) (K : Finset F) (j : ↥K ↪ E)
    (D : Graph W Z) (Y : M.Painting (Fin r)) (P : PairedParts W)
    (sides : Finset (Finset W)) (e : V → Option I) (d N : ℕ) (u γ L : ℝ) : Prop where
  names : Expand.Names G M f K j
  iso : ∀ x ∈ S, ∀ y, f y = f x → y = x
  live : ∀ x ∈ S, ∀ i, M.Inc (f x) i → i ∈ K
  unused : Disjoint (univ.map j) R
  adj : ∀ x, ∃ X ∈ insert ∅ (watch D (S.image f) sides),
    ∀ y ∈ S, (R ∩ G.bundle x y).Nonempty → f y ∈ X
  out : ∀ x ∈ S.image f, ∀ T ∈ P.blocks, x ∉ T
  inside : ∀ T ∈ sides, T ⊆ S.image f
  host : ∀ x ∈ S.image f, D.deg x ≤ d
  sep : (sides : Set (Finset W)).PairwiseDisjoint id
  parts : ∀ T ∈ sides, (∑ x ∈ T, (Y.freeCount x : ℝ)) ≤ (1100+4100/γ)*d
  near : ∀ y, (∑ x ∈ neighbors D (S.image f) y, (Y.freeCount x : ℝ)) ≤ (100+100/γ)*d/N
  old : ∀ x, ∃ T : Finset V, T ⊆ S ∧ (∀ y ∈ S, actual G R u x y ≠ 0 → y ∈ T) ∧
    (∑ y ∈ T, (Y.freeCount (f y):ℝ)) ≤ (100+100/γ)*d/N
  few : ∀ x ∈ S, (Y.freeCount (f x):ℝ) ≤ Stage.allowance d
  rare : ∀ i, ∑ y ∈ S.filter (fun y => e y = some i), (Y.freeCount (f y):ℝ) ≤ L

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    {d N : ℕ} {C : Grouping P J}

abbrev expanded (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d) :=
  hostGraph G (activeGraph C G Q) (vertices C G N d) (orig C G N d)

abbrev reserved (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) :=
  select (activeGraph C G Q) (vertices C G N d) E O

end
end MultiTotal.Physical
