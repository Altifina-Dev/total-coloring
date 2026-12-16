import MultiBalance.PairEstimates
import MultiBalance.Regional
import MultiBalance.Watch
import MultiBalance.Load
import MultiBalance.Ordinary
import MultiBalance.Strip

/-! Theorem 5.3 of the revised paper. The union and the total number
of misses at every live vertex are fixed before the choice of weights.
One proper recoloring satisfies all the conclusions at once. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U : Fin r → Finset (↥C ⊕ J.edgeSet)) {γ η : ℝ}

local notation "H" => onHost G P Q C J
local notation "R" => stripped G P Q C J U

structure Recolored (A : (R).Painting (Fin r))
    (w : G.PadVertex P N d → G.PadVertex P N d → ℝ) (η : ℝ) : Prop where
  matching : ∀ j, (H).Matching (paintClass A j)
  separate : Pairwise fun i j => Disjoint (paintClass A i) (paintClass A j)
  union : univ.biUnion (paintClass A) = strip G P Q C J U
  misses : ∀ x ∈ live G P N d, A.freeCount x = Round.missed (H) U x
  spread : A.Distributed (live G P N d) w (watch G P Q) d
  ordinary : ∀ i, P.opposite i = i → ∀ j,
    (boundaryCount G P Q C J (paintClass A) i j : ℝ) ≤
      density G P d i * d + 3 * 10^8 * (d:ℝ)^((1:ℝ)/3)
  paired : PairedBalance G P Q C J (paintClass A) η

variable (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
      (side G P N d true) (side G P N d false) x y)
    (thin : ∀ j, (onHost G P Q C J).Matching (U j)) (dis : Pairwise fun i j => Disjoint (U i) (U j))

include pads safe thin dis

theorem theorem_5_3 (ready : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (host : ∀ v, (G.padHost P Q).deg v = d)
    (np : 0 < N) (gp : 0 < γ) (half : d ≤ 2*r) (scale : BalanceScale N d γ η)
    (tot : Totals G P Q (Round.missed (H) U) γ η) (counts : Counts G P Q C J U γ η)
    (w : G.PadVertex P N d → G.PadVertex P N d → ℝ)
    (weight : WeightTest (live G P N d) w (Round.missed (H) U) d) :
    ∃ A : (R).Painting (Fin r), Recolored G P Q C J U A w η := by
  obtain ⟨F,parts,out⟩ := parts_family G P N d bounds
  obtain ⟨B,_⟩ := strip_colors G P Q C J U pads safe thin dis
  have same (A : (R).Painting (Fin r)) :
      ∀ x ∈ live G P N d, A.freeCount x = Round.missed (H) U x :=
    strip_misses G P Q C J U pads safe thin dis A
  obtain ⟨A,good,spread⟩ := B.regional F (live G P N d) w (watch G P Q) out
    ready.pos half (watch_sub G P Q) (fun x => by
      convert watch_few G P Q host x using 1
      exact congrArg Finset.card (by ext S; simp only [mem_filter]))
    (watch_extra G P Q B tot (same B) ready.pos np gp scale.fit) (same B) weight
  have agree (i) (hi : P.opposite i ≠ i) (j) :=
    paintClass_boundary_eq G P Q C J A i j (strip_base G P Q C J U pads safe hi)
  have sums (i) (hi : P.opposite i ≠ i) :
      (∑ j, boundaryCount G P Q C J (paintClass A) i j) =
        ∑ j, boundaryCount G P Q C J U i j := by
    simp_rw [agree i hi]
    exact strip_total G P Q C J U pads safe thin dis A i hi
  refine ⟨A,paintClass_matching A,paintClass_disjoint A,paintClass_union A,
    same A,spread,?_,?_⟩
  · intro i hi j
    exact ordinary_bound G P Q C J A ready bounds reg pads safe i j
      (spread.size j _ (watch_side G P Q hi false))
  · exact paired_balance G P Q C J U (paintClass A) A F parts good agree sums
      (total_boundary_le G P Q C J U dis) counts ready.pos half scale

end
end MultiTotal.Stage
