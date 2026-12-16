import MultiBalance.OrdinaryCoverage

/-!
## The ordinary boundary estimate in Theorem 5.3

For one color every virtual edge between the two sides contributes
equally to their coverage. The remaining contributions on the long
side are the boundary and port incidences. Only a short-side miss
can increase their sum above the offset.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] {Z : Finset (↥C ⊕ J.edgeSet)}

local notation "H" => onHost G P Q C J
local notation "Y" => G.padEmbed P N d

variable (A : ((onHost G P Q C J).spanning Z).Painting (Fin r))

theorem paintClass_sides (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
       (side G P N d true) (side G P N d false) x y) (i : I) (j : Fin r) :
    A.coverage (padSide (Y) (i,true)) j = A.coverage (padSide (Y) (i,false)) j +
      (boundaryCount G P Q C J (paintClass A) i j + auxCount G P Q C J (paintClass A) i j) :=
  paintClass_cut (G := H) (Z := Z) A j (baseNames G P Q C J)
    (padSide (Y) (i,true)) (padSide (Y) (i,false))
    (boundaryCount G P Q C J (paintClass A) i j) (auxCount G P Q C J (paintClass A) i j)
    (virtual_opposite G P Q C J pads safe (paintClass A j) i)
    (short_empty G P Q C J (paintClass A) i j) (long_split G P Q C J (paintClass A) i j)

theorem paintClass_tally (ready : Ready N d) (bounds : G.PadBounds P N d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
       (side G P N d true) (side G P N d false) x y) (i : I) (j : Fin r) :
    boundaryCount G P Q C J (paintClass A) i j + auxCount G P Q C J (paintClass A) i j +
      ((padSide (Y) (i,true)).filter fun x => ¬ A.hit j x).card =
      G.padOffset P d i + ((padSide (Y) (i,false)).filter fun x => ¬ A.hit j x).card :=
  paintClass_offset (G := H) (Z := Z) A j (padSide (Y) (i,true)) (padSide (Y) (i,false))
    (boundaryCount G P Q C J (paintClass A) i j) (auxCount G P Q C J (paintClass A) i j)
    (G.padOffset P d i) (paintClass_sides G P Q C J A pads safe i j) (offset_sides G P ready bounds i)

private theorem ordinary_estimate {b a x y k d : ℕ} {β : ℝ} (pos : 0 < d)
    (eq : b + a + x = k + y) (high : (k : ℝ) ≤ β * d + 2)
    (miss : (y : ℝ) ≤ 2 * 10^8 * (d : ℝ)^((1:ℝ)/3)) :
    (b : ℝ) ≤ β * d + 3 * 10^8 * (d : ℝ)^((1:ℝ)/3) := by
  have nat : b ≤ k + y := by omega
  have le := Nat.cast_le (α := ℝ) |>.mpr nat
  rw [Nat.cast_add] at le
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from pos)
  have base := Real.one_le_rpow one (by norm_num : (0 : ℝ) ≤ 1 / 3)
  linarith only [le, high, miss, base]

theorem ordinary_bound (ready : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
       (side G P N d true) (side G P N d false) x y) (i : I) (j : Fin r)
    (miss : (((padSide (Y) (i,false)).filter fun x => ¬ A.hit j x).card : ℝ) ≤
      2 * 10^8 * (d : ℝ)^((1:ℝ)/3)) :
    (boundaryCount G P Q C J (paintClass A) i j : ℝ) ≤
      density G P d i * d + 3 * 10^8 * (d : ℝ)^((1:ℝ)/3) :=
  ordinary_estimate ready.pos (paintClass_tally G P Q C J A ready bounds pads safe i j)
    (offset_density G P reg ready.pos i).2 miss

end
end MultiTotal.Stage
