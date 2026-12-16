import MultiPlacement.CountsBounds
import MultiSide.Estimates
import MultiDivision.Labels
import MultiBalance.Estimates

/-! The same combined painting accounts for both palettes. The
density controls the average late coverage at any balanced part.
Ungrouped parts admit the sharper estimate from the early sum. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    {C : Grouping P J} {d r p : ℕ} {b θ ν t z γ : ℝ} {M : Fin r → Finset E}
    {D : Finset E} {Z : Finset V} {L : Finset (Finset V)} {paint : V → Option (Fin r)}
    {H : SimpleGraph V} [DecidableRel H.Adj] {f : ↥Z → Fin r ⊕ Fin p}
    {Y : (G.spanning D).Painting (Fin p)}
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    (joined : Bits.Joined G (G.keptEdges P) D M H d θ ν Z L paint Y A f)
    (one : ∀ c, G.Matching (M c))

include joined

include one in
theorem joined_count (S : Finset V) (c : Fin r) :
    A.coverage S (.inl c) = incidences G (M c) S :=
  A.coverage_matching (M c) _ (one c) (fun x => joined.original x c) S

theorem joined_fresh (S : Finset V) (c : Fin p) :
    A.coverage S (.inr c) = Y.coverage S c :=
  Y.coverage_of_hit A Function.Embedding.inr joined.fresh S c

include one in
theorem joined_total (dp : 0 < d) (i : I) :
    ((∑ x ∈ P.part i, (G.spanning D).deg x : ℕ):ℝ) +
      (∑ c, (incidences G (M c) (P.part i):ℝ)) = Stage.density G P d i*d^2 := by
  have total := A.total_real (P.part i)
  rw [Fintype.sum_sum_type] at total
  simp only [joined_count joined one,joined_fresh joined,Y.total_real] at total
  rw [add_comm,total,← Stage.density_eq G P dp]
  simp only [partLoad,G.spanning_deg]

theorem joined_average (dp : 0 < d) (i : I)
    (range : ∀ c l, Y.coverage (P.part i) c ≤ Y.coverage (P.part i) l + 2) (c : Fin p) :
    (A.coverage (P.part i) (.inr c):ℝ) ≤
      2 + Stage.density G P d i*(d:ℝ)^2/p := by
  rw [joined_fresh joined,← Stage.density_eq G P dp]
  apply Stage.within_mean _ range
  have total := A.coverage_total (P.part i)
  rw [Fintype.sum_sum_type] at total
  simp only [joined_fresh joined,G.spanning_deg] at total
  exact (Nat.le_add_left _ _).trans_eq total

variable {picked : I → Prop} (late : Side.Estimates P picked Y t z)

include late

theorem joined_selected (i : I) (sel : picked i) (c : Fin p) :
    (A.coverage (P.part i) (.inr c):ℝ) ≤ z := by
  rw [joined_fresh joined]
  exact (late.selected i sel).1 c

include one in
theorem Counts.fresh (h : Counts C G M d b) (dp : 0 < d)
    (gp : 0 < γ) (pal : r+p = d+2) (low : γ*d ≤ p)
    (i : I) (hi : i ∈ C.K) (old : ¬picked i) (c : Fin p) :
    (A.coverage (P.part i) (.inr c):ℝ) ≤
      Stage.density G P d i*d + 2 + (d:ℝ)^((9:ℝ)/10)/γ := by
  rw [joined_fresh joined]
  exact late.counts i old gp (by unfold Stage.density; positivity)
    ((Nat.add_comm _ _).trans pal) low (joined_total joined one dp i) (h.total i hi) c

end
end MultiTotal.Placement
