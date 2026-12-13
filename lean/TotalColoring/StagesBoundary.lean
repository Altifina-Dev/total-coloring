import TotalColoring.StagesSizes
import TotalColoring.StagesIncidence
import TotalColoring.StagesPorts

/-! Boundary totals after projection. The offset includes all potential
ports. The count of ports actually used cancels between paired parts. -/

namespace TotalColoring.Host.Parts

open Finset SimpleGraph Restore Round
open scoped Classical

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V] {L γ : ℝ} {d r : ℕ}

private theorem offset_error (reg : G.IsRegularOfDegree d) (hd : 0 < d)
    (rd : r ≤ d) (i : I) :
    0 ≤ (r : ℝ) * P.offset G d i - r * ((P.load G i : ℝ) / d) ∧
    (r : ℝ) * P.offset G d i - r * ((P.load G i : ℝ) / d) ≤ 2 * d := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have eq : (P.offset G d i : ℝ) =
      (P.load G i : ℝ) / d + (Fintype.card (P.Port G d i) : ℝ) / d := by
    rw [← add_div, eq_div_iff dp.ne', ← Nat.cast_add, ← Nat.cast_mul, P.load_ports G reg i]
  have few : (Fintype.card (P.Port G d i) : ℝ) / d ≤ 2 := by
    rw [div_le_iff₀ dp]
    exact_mod_cast (P.ports_few G hd i).le
  rw [eq, mul_add, add_sub_cancel_left]
  refine ⟨by positivity, ?_⟩
  exact (mul_le_mul (Nat.cast_le.mpr rd) few (by positivity) dp.le).trans_eq (mul_comm _ _)

variable [Fintype I] (R : P.Rows G L d) [DecidableEq (P.Vertex G L d)]

theorem boundary_estimates (reg : G.IsRegularOfDegree d) (ready : Ready L d)
    (h : P.Bounds G d L) (gp : 0 < γ) (gl : γ ≤ 1) (s : ℝ) (rd : r ≤ d)
    (J : Fin r → SimpleGraph (P.Vertex G L d)) (thin : ∀ c, Thin (J c))
    (sep : Pairwise fun c b => Disjoint (J c) (J b))
    (allowed : ∀ c x y, (J c).Adj x y → (P.host G R).Adj x y ∨
      ∃ i, across (P.longSet G L d i) (P.shortSet G L d i) (x,y))
    (pure : ∀ i c, ∀ z ∈ P.shortSet G L d i, (J c).neighborFinset z ⊆ P.longSet G L d i)
    (long : ∀ i, (∑ x ∈ P.longSet G L d i, (requests J x : ℝ)) ≤ 7008 * d / γ)
    (short : ∀ i, (∑ x ∈ P.shortSet G L d i, (requests J x : ℝ)) ≤ 7008 * d / γ)
    (diff : ∀ i, P.opposite i ≠ i →
      |(∑ x ∈ P.longSet G L d i, (requests J x : ℝ)) -
        (∑ x ∈ P.shortSet G L d i, (requests J x : ℝ))| ≤
          16 * d / (γ * s) + (d : ℝ) ^ ((9 : ℝ) / 10)) :
    (∀ i, |(∑ c, P.boundaryCount G (J c) i) - r * ((P.load G i : ℝ) / d)| ≤
      14020 * d / γ) ∧
    ∀ i, P.opposite i ≠ i →
      |∑ c, (P.boundaryCount G (J c) i - P.boundaryCount G (J c) (P.opposite i) -
        ((P.part i).card : ℝ) + (P.part (P.opposite i)).card)| ≤
          32 * d / (γ * s) + 2 * (d : ℝ) ^ ((9 : ℝ) / 10) := by
  have eq (i : I) :
      (∑ c, P.boundaryCount G (J c) i) + (∑ c, P.portCount G (J c) i) =
        (r : ℝ) * P.offset G d i - (∑ x ∈ P.longSet G L d i, (requests J x : ℝ)) +
        (∑ x ∈ P.shortSet G L d i, (requests J x : ℝ)) := by
    have result := Stages.outside_sum J thin _ _ (pure i)
    have sides := (P.size_sides G reg ready h i).2.2.2
    have split (c : Fin r) := P.outside_eq G R (J c) (allowed c) i
    simp only [split, sum_add_distrib, ← sides, Nat.cast_add, add_sub_cancel_left] at result
    exact result
  constructor
  · intro i
    have lp : 0 ≤ ∑ x ∈ P.longSet G L d i, (requests J x : ℝ) :=
      sum_nonneg fun _ _ => Nat.cast_nonneg _
    have sp : 0 ≤ ∑ x ∈ P.shortSet G L d i, (requests J x : ℝ) :=
      sum_nonneg fun _ _ => Nat.cast_nonneg _
    have pp : 0 ≤ ∑ c, P.portCount G (J c) i :=
      sum_nonneg fun c _ => P.portCount_nonneg G (J c) i
    have ports := P.portCount_total G J sep ready.pos i
    obtain ⟨low, high⟩ := P.offset_error G reg ready.pos rd i
    have room : (d : ℝ) ≤ d / γ :=
      (le_div_iff₀ gp).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) gl)
    simp only [mul_div_assoc] at long short ⊢
    rw [abs_le]
    constructor <;> linarith only [eq i, lp, sp, pp, ports, low, high, room, long i, short i]
  · intro i paired
    have other : P.opposite (P.opposite i) ≠ P.opposite i := P.inv.injective.ne paired
    have same : (∑ c, P.portCount G (J c) i) = ∑ c, P.portCount G (J c) (P.opposite i) :=
      sum_congr rfl fun c _ => P.portCount_opposite G (J c) i
    have shift := congrArg (Nat.cast : ℕ → ℝ) (P.paired_offset G reg ready.pos i)
    rw [Nat.cast_add, Nat.cast_add] at shift
    have scale := congrArg (fun x : ℝ => (r : ℝ) * x) shift
    simp only [mul_div_assoc] at diff ⊢
    obtain ⟨li, hi⟩ := abs_le.mp (diff i paired)
    obtain ⟨lj, hj⟩ := abs_le.mp (diff (P.opposite i) other)
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, abs_le]
    constructor <;> linarith only [eq i, eq (P.opposite i), same, scale, li, hi, lj, hj]

end TotalColoring.Host.Parts
