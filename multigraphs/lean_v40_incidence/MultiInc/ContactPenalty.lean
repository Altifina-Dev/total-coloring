import MultiInc.Contact

/-! A subsequent exchange can add one incidence per color on a
given part. The refined bound on a part of a prescribed type uses
the early estimate for its own kind of core. -/

namespace MultiTotal.Stage.ContactEstimates

open Finset Graph TotalColoring.Host

variable {V E I : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {d r p : ℕ}
    {M N : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    {picked : I → Prop} {γ η β a q : ℝ}
    (h : ContactEstimates G P M picked d γ η)
    (penalty : ∀ i c, N.coverage (P.part i) c ≤ M.coverage (P.part i) c + 1)

include h penalty

theorem general (gp : 0 < γ) (en : 0 ≤ η)
    (cost : η*d + Side.limit d γ η + 3 + (d:ℝ)^((9:ℝ)/10)/γ ≤ Real.sqrt β*d)
    (i : I) (c : Fin r ⊕ Fin p) :
    (N.coverage (P.part i) c:ℝ) ≤ density G P d i*d + Real.sqrt β*d := by
  have fee : 0 ≤ (d:ℝ)^((9:ℝ)/10)/γ := by positivity
  have cap : 0 ≤ Side.limit d γ η := by unfold Side.limit; positivity
  have mass : 0 ≤ density G P d i*d := by unfold density; positivity
  have add : 0 ≤ η*d := by positivity
  refine (Nat.cast_le.mpr (penalty i c) : (N.coverage (P.part i) c:ℝ) ≤ _).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  rcases c with c | c
  · linarith only [h.early i c,cost,cap,fee]
  by_cases sel : picked i
  · linarith only [h.selected i sel c,cost,fee,mass,add]
  · linarith only [h.other i sel c,cost,cap,add]

theorem typed (gp : 0 < γ) (dp : 0 < d) (pal : d ≤ 2*r)
    {i : I} (off : ¬picked i) (den : density G P d i ≤ a)
    (cost : 2*a*d + 3 + 3*(d:ℝ)^((7:ℝ)/8) + (d:ℝ)^((9:ℝ)/10)/γ ≤ q*d)
    (c : Fin r ⊕ Fin p) : (N.coverage (P.part i) c:ℝ) ≤ q*d := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have an : 0 ≤ a := le_trans (by unfold density; positivity) den
  have mass := mul_nonneg an dn
  have one := mul_le_mul_of_nonneg_right den dn
  have old : 0 ≤ (d:ℝ)^((7:ℝ)/8) := by positivity
  have fee : 0 ≤ (d:ℝ)^((9:ℝ)/10)/γ := by positivity
  refine (Nat.cast_le.mpr (penalty i c) : (N.coverage (P.part i) c:ℝ) ≤ _).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  rcases c with c | c
  · by_cases fix : P.opposite i = i
    · linarith only [h.ordinary i fix c,cost,one,mass,fee]
    have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
    have two : (d:ℝ) ≤ 2*r := by exact_mod_cast pal
    have pay : density G P d i*(d:ℝ)^2/r ≤ 2*a*d := by
      apply (div_le_iff₀ rp).mpr
      calc
        _ ≤ a*(d:ℝ)^2 := mul_le_mul_of_nonneg_right den (sq_nonneg _)
        _ = a*d*d := by ring
        _ ≤ a*d*(2*r) := mul_le_mul_of_nonneg_left two mass
        _ = _ := by ring
    linarith only [h.paired i fix c,pay,cost,old,fee]
  · linarith only [h.other i off c,cost,one,mass,old]

end MultiTotal.Stage.ContactEstimates
