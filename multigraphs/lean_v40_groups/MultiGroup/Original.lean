import MultiGroup.Physical
import MultiGroup.Signed
import MultiReserve.Load
import MultiLate.Remaining

/-! The integer entering the two slack prescriptions can be
computed from the actual edge names left after the early colors. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}


variable {Y : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {p : ℕ} {κ δ : ℝ} {paint : ↥(active G P N d) → Option (Fin r)}

local notation "U" => translate G P Q (uncolored Y)

theorem signed_original (reg : ∀ x, G.deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (thin : ∀ c, (H₀).Matching (Y c))
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) (pal : p + r = d + 2)
    {i : I} (hi : P.opposite i ≠ i) (a : K)
    (ha : (A a).map (put (X)) = (P.part i).map Function.Embedding.inl)
    (hb : (B a).map (put (X)) = (P.part (P.opposite i)).map Function.Embedding.inl) :
    (Group.signedLate p (hits G (P.part i) (U)) (hits G (P.part (P.opposite i)) (U))
      (((P.part i).card : ℤ) - (P.part (P.opposite i)).card) : ℝ) = -2 * (((((P.part i).card : ℤ) - (P.part (P.opposite i)).card) : ℤ) : ℝ) -
        ∑ c, discrepancy (H₀) (Y c) (A a) (B a) := by
  have diff : (G.partLoad P i : ℤ) - G.partLoad P (P.opposite i) = (d:ℤ) * (((P.part i).card : ℤ) - (P.part (P.opposite i)).card) := by
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul]
    exact paired_diff G P reg hi
  refine Group.signed_identity _ _ _ diff (translate_sum G P Q Y sep i)
    (translate_sum G P Q Y sep (P.opposite i)) (by rwa [Fintype.card_fin]) ?_
  intro c
  simp only [Int.cast_sub,Int.cast_natCast]
  exact discrepancy_original G P Q pads (Y c) (thin c) hi ha hb

theorem signed_original_bound (reg : ∀ x, G.deg x = d) (geom : G.Geometry P N d θ η)
    (dp : 0 < (d : ℝ)) (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (thin : ∀ c, (H₀).Matching (Y c))
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) (pal : p + r = d + 2)
    (left : Remaining G P Q A B S R F Y paint p η κ δ)
    {i : I} (hi : P.opposite i ≠ i) (a : K)
    (ha : (A a).map (put (X)) = (P.part i).map Function.Embedding.inl)
    (hb : (B a).map (put (X)) = (P.part (P.opposite i)).map Function.Embedding.inl)
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) :
    |(Group.signedLate p (hits G (P.part i) (U)) (hits G (P.part (P.opposite i)) (U))
      (((P.part i).card : ℤ) - (P.part (P.opposite i)).card) : ℝ)| ≤ (κ + 4*δ) * Walk.width (A a) (B a) + 23*η*d := by
  refine Group.signed_bound _ (signed_original G P Q reg pads thin sep pal hi a ha hb)
    ?_ (left.balance a).imbalance tail
  simp only [Int.cast_sub,Int.cast_natCast]
  exact paired_small G P reg geom dp hi

end
end MultiTotal.Stage
