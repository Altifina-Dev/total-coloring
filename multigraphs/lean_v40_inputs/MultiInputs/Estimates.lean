import MultiRestriction.GroupSum
import MultiRestriction.VirtualBound
import MultiIteration.Regular

/-! Estimates on the original graph. The prescribed family, the
two types of neighborhood and all padding blocks are tested against
one and the same family of matchings. -/

namespace MultiTotal.Inputs

open Finset Division Division.Frame Iteration
open scoped Classical
noncomputable section

open Restriction Projection

variable {V E I J C K : Type} {G : Graph V E} {p t : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {Y R : K → Finset V} {X U H : Finset (Finset V)}
    {A : Finset E} {N : ℕ} {b η δ : ℝ} {M : Fin t → Finset E}
    {D F : Fin t → Finset (V × V)}

structure Estimates (T : Frame P C) (L Z : I → Finset V) (Y R : K → Finset V)
    (X U : Finset (Finset V)) (A : Finset E) (N : ℕ) (δ η b : ℝ)
    (M : Fin t → Finset E) (D F : Fin t → Finset (V × V)) : Prop where
  family : Family T L Z (univ \ A) M D F
  virtual : ∀ x, used G M T.virtual x + added F x + (G.star (A ∩ T.virtual) x).card ≤
    ((G.star T.virtual x).card:ℝ) + (T.D:ℝ)^((4:ℝ)/5)
  one : ∀ x ∈ P.X ∪ P.W, misses G M D F {x} ≤ (T.D:ℝ)^((4:ℝ)/5)
  tests : ∀ S ∈ X, misses G M D F S ≤ 4*(S.card:ℝ)+(T.D:ℝ)^((4:ℝ)/5)
  near : ∀ S ∈ U, misses G M D F S ≤ (100+100/δ)*T.D/N
  left : ∀ i, misses G M D F (Y i) ≤ (1100+4100/δ)*T.D
  right : ∀ i, misses G M D F (R i) ≤ (1100+4100/δ)*T.D
  results : ∃ H W, Restriction.Bounds T L Z H W N δ η b M D F

theorem estimates {W : Finset V} {a : ℕ}
    (fam : Family T L Z (univ \ A) M D F) (num : Restriction.Bounds T L Z H W N δ η b M D F)
    (tests : Regular P Y R H T.D N a) (xh : X ⊆ H) (uh : U ⊆ H)
    (few : ∀ S ∈ U, S.card ≤ T.D ∧ ((W ∩ S).card:ℝ) ≤ 2*(T.D:ℝ)^((7:ℝ)/8))
    (l : ∀ i, ((W ∩ Y i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8))
    (r : ∀ i, ((W ∩ R i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8)) :
    Estimates T L Z Y R X U A N δ η b M D F := by
  refine ⟨fam,fun x => fam.virtual_bound ?_ x (num.slots x),num.one,
    fun S h => num.tests S (xh h),fun S h => num.near S (uh h) (few S h).1 (few S h).2,
    fun i => num.large _ (tests.left i) (l i),fun i => num.large _ (tests.right i) (r i),
    H,W,num⟩
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'

end
end MultiTotal.Inputs
