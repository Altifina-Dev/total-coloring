import MultiStep.Back
import MultiStep.Free

/-! On original vertices of a paired part every surviving incidence
is a boundary incidence. Hence the paired balance after recoloring
gives both occupation bounds and the free-side discrepancy. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {P : Parts I V} {d N r : ℕ} {Q : G.PadGraphs P N d}
    {C : Finset (G.padHost P Q).EdgeType} {J : SimpleGraph (G.PadVertex P N d)}
    {U : Fin r → Finset (↥C ⊕ J.edgeSet)}
    {A : (stripped G P Q C J U).Painting (Fin r)}
    {R F : Finset (G.padHost P Q).EdgeType} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {w : G.PadVertex P N d → G.PadVertex P N d → ℝ} {η θ : ℝ}

local notation "H" => G.padHost P Q

theorem Returned.coverage (t : Returned G P Q C J U A R F T)
    (X : Finset (G.PadVertex P N d)) (j : Fin r) :
    Walk.hits (H) (T j) X = (A.coverage X j : ℝ) := by
  unfold Walk.hits Painting.coverage
  exact congrArg (fun Z : Finset (G.PadVertex P N d) => (Z.card : ℝ))
    (filter_congr fun x _ => t.hit j x)

variable [DecidableRel J.Adj]
    (t : Returned G P Q C J U A R F T)
    (a : Recolored G P Q C J U A w η)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
      (side G P N d true) (side G P N d false) x y)

include t pads safe

theorem Returned.paired_hits (i : I) (hi : P.opposite i ≠ i) (j : Fin r) :
    Walk.hits (H) (T j) ((P.part i).map Function.Embedding.inl) =
      (boundaryCount G P Q C J (paintClass A) i j : ℝ) := by
  rw [t.coverage]
  exact congrArg (fun n : ℕ => (n : ℝ))
    (paintClass_boundary_eq G P Q C J A i j (strip_base G P Q C J U pads safe hi)).symm

include a

theorem Returned.occupied (dp : 0 < d) (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (small : ∀ i, P.opposite i ≠ i → density G P d i ≤ η)
    (i : I) (hi : P.opposite i ≠ i) (j : Fin r) :
    Walk.Occupied (H) (T j) ((P.part i).map Function.Embedding.inl)
      ((P.part (P.opposite i)).map Function.Embedding.inl) η d := by
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have bound (k : I) (hk : P.opposite k ≠ k) :
      Walk.hits (H) (T j) ((P.part k).map Function.Embedding.inl) ≤ 3 * η * d := by
    rw [t.paired_hits pads safe k hk j]
    exact Walk.hits_le (Nat.cast_pos.mpr dp) (by exact_mod_cast half : (d:ℝ) ≤ 2*r)
      big (small k hk) (a.paired.bound k hk j)
  refine ⟨bound i hi, bound _ other, ?_⟩
  rw [t.paired_hits pads safe i hi j, t.paired_hits pads safe _ other j, card_map, card_map]
  exact (a.paired.discrepancy i hi).1 j

theorem Returned.occupied_geometry (dp : 0 < d) (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (geom : G.Geometry P N d θ η) (i : I) (hi : P.opposite i ≠ i) (j : Fin r) :
    Walk.Occupied (H) (T j) ((P.part i).map Function.Embedding.inl)
      ((P.part (P.opposite i)).map Function.Embedding.inl) η d :=
  t.occupied a pads safe dp half big
    (fun k hk => (density_bound G P dp geom ⟨k,hk⟩).2) i hi j

end
end MultiTotal.Stage
