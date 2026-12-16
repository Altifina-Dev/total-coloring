import MultiPlacement.Counts
import MultiPlacement.CountsJoined
import MultiPlacement.Combine
import MultiSide.Plain

/-! Record the coverage estimates before a trade. The same painting
has the early counts and both estimates on unreplaced late colors. -/

namespace MultiTotal.FixedTrade

open Finset Graph TotalColoring.Host Placement
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    {C : Grouping P J} {d r p : ℕ} {b θ ν t γ η : ℝ} {M : Fin r → Finset E}
    {D : Finset E} {Z : Finset V} {L : Finset (Finset V)} {paint : V → Option (Fin r)}
    {H : SimpleGraph V} [DecidableRel H.Adj] {f : ↥Z → Fin r ⊕ Fin p}
    {Y : (G.spanning D).Painting (Fin p)}
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    {picked : I → Prop}

structure Coverage (C : Grouping P J) (G : Graph V E) (picked : I → Prop)
    (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
    (d : ℕ) (b γ η : ℝ) : Prop where
  grouped : ∀ i ∉ C.K, ∀ c, (A.coverage (P.part i) (.inl c):ℝ) ≤
    3*(d:ℝ)^((7:ℝ)/8) + b*d
  ordinary : ∀ i ∈ C.K, P.opposite i = i → ∀ c,
    (A.coverage (P.part i) (.inl c):ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8) + Stage.density G P d i*d
  paired : ∀ i ∈ C.K, P.opposite i ≠ i → ∀ c,
    (A.coverage (P.part i) (.inl c):ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8) + (2 + Stage.density G P d i*(d:ℝ)^2/r)
  selected : ∀ i, picked i → ∀ c,
    (A.coverage (P.part i) (.inr c):ℝ) ≤ Side.limit d γ η
  average : ∀ i, ¬picked i → ∀ c,
    (A.coverage (P.part i) (.inr c):ℝ) ≤ 2 + Stage.density G P d i*(d:ℝ)^2/p
  fresh : ∀ i ∈ C.K, ¬picked i → ∀ c,
    (A.coverage (P.part i) (.inr c):ℝ) ≤
      Stage.density G P d i*d + 2 + (d:ℝ)^((9:ℝ)/10)/γ

theorem coverage_pos (sc : Attach.Scale p d t γ η) : 0 < d := by
  by_contra! h
  have large := sc.large
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at large
  norm_num at large

theorem coverage (joined : Bits.Joined G (G.keptEdges P) D M H d θ ν Z L paint Y A f)
    (one : ∀ c, G.Matching (M c)) (late : Side.Estimates P picked Y t (Side.limit d γ η))
    (spread : Spread P picked Y) (counts : Counts C G M d b)
    (sc : Attach.Scale p d t γ η) (pal : r+p = d+2) :
    Coverage C G picked A d b γ η := by
  have dp := coverage_pos sc
  refine ⟨?_,?_,?_,joined_selected joined late,
    fun i old => joined_average joined dp i (spread.plain i old),
    Counts.fresh joined one late counts dp sc.gp pal sc.pal⟩
  · intro i hi c
    rw [joined_count joined one]
    exact counts.grouped i hi c
  · intro i hi fixed c
    rw [joined_count joined one]
    exact counts.ordinary i hi fixed c
  · intro i hi pair c
    rw [joined_count joined one]
    exact counts.paired i hi pair c

end
end MultiTotal.FixedTrade
