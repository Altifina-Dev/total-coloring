import MultiPhysical.Zones
import MultiReserve.Load
import MultiSurvive.Small
import MultiGroup.Signed

/-! A small pair can be presented in either order. The mass
bounds apply in both orders, and reversing the parts negates the
signed late count without changing its absolute value. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical MultiTotal.Group Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    {d p N : ℕ} {θ η : ℝ} {small : I → Prop}

theorem part_gap (regular : ∀ x, G.deg x = d) (geo : G.SmallBounds P small d θ η)
    (dp : 0 < d) (i : I) (sm : small i) (pair : P.opposite i ≠ i) :
    |((P.part i).card:ℝ)-(P.part (P.opposite i)).card| ≤ 2*η*d := by
  have bound (j : I) (hj : small j) : (G.partLoad P j:ℝ) ≤ η*d^2 := by
    rw [partLoad,Nat.cast_sum]
    exact geo.mass j hj
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,← Stage.paired_diff G P regular pair]
  have la := bound i sm
  have lb := bound _ (geo.paired i sm)
  have a := Nat.cast_nonneg (α := ℝ) (G.partLoad P i)
  have b := Nat.cast_nonneg (α := ℝ) (G.partLoad P (P.opposite i))
  rw [abs_le]
  constructor <;> linarith only [a,b,la,lb]

private theorem reverse_count (p a b x y : ℕ) :
    |signedLate p a b ((x:ℤ)-y)| = |signedLate p b a ((y:ℤ)-x)| := by
  have eq : signedLate p a b ((x:ℤ)-y) = -signedLate p b a ((y:ℤ)-x) := by
    unfold signedLate
    ring
  rw [eq,abs_neg]

variable [Fintype V] (C : Grouping P J)

local notation "L" => Physical.A C G N d
local notation "R" => Physical.B C G N d
local notation "v" => orig C G N d

theorem signed_oriented (regular : ∀ x, G.deg x = d) (geo : G.SmallBounds P small d θ η)
    (nonempty : ∀ i, (P.part i).Nonempty) (dp : 0 < d)
    (f : Finset ↥(vertices C G N d) → ℕ)
    (pay : ∀ a : Core C, (R a).Nonempty →
      |((L a).card:ℝ)-(R a).card| ≤ 2*η*d → width (L a) (R a) ≤ 1.06*d →
      100 * |signedLate p (f (L a)) (f (R a)) (((L a).card:ℤ)-(R a).card)| ≤ p)
    (i : I) (sm : small i) (pair : P.opposite i ≠ i) :
    let s := ((P.part i).card:ℤ)-(P.part (P.opposite i)).card
    (s.natAbs:ℝ) ≤ 2*η*d ∧
      100 * |signedLate p (f ((P.part i).map v)) (f ((P.part (P.opposite i)).map v)) s| ≤ p := by
  have gap := part_gap regular geo dp i sm pair
  constructor
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,
      Int.cast_natCast,Int.cast_natCast]
    exact gap
  have charge (a : Core C) (j : I) (eq : (mixed C).head a = j)
      (sj : small j) (ne : P.opposite j ≠ j) :
      100 * |signedLate p (f ((P.part j).map v)) (f ((P.part (P.opposite j)).map v))
        (((P.part j).card:ℤ)-(P.part (P.opposite j)).card)| ≤ p := by
    have bill := pay a
    rw [Physical.A,Physical.B,lhs_eq,rhs_eq,Grouping.L,Grouping.R,eq,ite_eq_right ne] at bill
    simp only [width,card_map] at bill
    refine bill (nonempty _).map (part_gap regular geo dp j sj ne) ?_
    have lt : (d:ℝ) ≤ 1.06*d := by linarith only [Nat.cast_nonneg (α := ℝ) d]
    exact (max_le (Nat.cast_le.mpr (geo.order j sj))
      (Nat.cast_le.mpr (geo.order _ (geo.paired j sj)))).trans lt
  have out : i ∉ (mixed C).K := fun hi => pair (mem_filter.mp hi).2
  obtain ⟨a,ha⟩ := (mixed C).cover i out
  rcases ha with ha | ha
  · exact charge a i ha.symm sm pair
  have reverse := charge a (P.opposite i) (by rw [ha,P.inv]) (geo.paired i sm)
    (by rw [P.inv]; exact Ne.symm pair)
  rw [P.inv] at reverse
  rw [reverse_count]
  exact reverse

end
end MultiTotal.Contacts
