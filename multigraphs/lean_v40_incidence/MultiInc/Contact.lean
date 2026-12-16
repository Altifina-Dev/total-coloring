import MultiSide.Estimates
import MultiSide.Plain
import MultiDivision.Labels
import MultiDivision.Combine
import MultiLate.Estimate

/-! Read the part incidences directly from the merged painting.
The sum over the two palettes is the full load of the kept names,
including both endpoints of any name internal to one side. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Walk Bits
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V) {r p : ℕ}

structure ContactEstimates (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
    (picked : I → Prop) (d : ℕ) (γ η : ℝ) : Prop where
  early : ∀ i c, (A.coverage (P.part i) (.inl c):ℝ) ≤ density G P d i*d + η*d
  ordinary : ∀ i, P.opposite i = i → ∀ c, (A.coverage (P.part i) (.inl c):ℝ) ≤
    density G P d i*d + 3*(d:ℝ)^((7:ℝ)/8)
  paired : ∀ i, P.opposite i ≠ i → ∀ c, (A.coverage (P.part i) (.inl c):ℝ) ≤
    2 + density G P d i*(d:ℝ)^2/r + 2*(d:ℝ)^((7:ℝ)/8)
  selected : ∀ i, picked i → ∀ c, (A.coverage (P.part i) (.inr c):ℝ) ≤
    Side.limit d γ η
  other : ∀ i, ¬picked i → ∀ c, (A.coverage (P.part i) (.inr c):ℝ) ≤
    density G P d i*d + 2 + (d:ℝ)^((9:ℝ)/10)/γ

variable [Fintype V] [Fintype I] {d N m : ℕ} (Q : G.PadGraphs P N d)
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {J : SimpleGraph V} [DecidableRel J.Adj] {ρ ν : ℝ} {O : Finset V}
    {W : Finset (Finset V)} {paint : V → Option (Fin r)}
    {M : (G.spanning (translate G P Q (uncolored Z))).Painting (Fin p)}
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    {f : ↥O → Fin r ⊕ Fin p} {θ γ η : ℝ} {picked : I → Prop}

local notation "D" => translate G P Q (uncolored Z)
local notation "U" => fun c => translate G P Q (Z c)

theorem initial_count (joined : Joined G (G.keptEdges P) (D) (U) J d ρ ν O W paint M A f)
    (i : I) (c : Fin r) :
    (A.coverage (P.part i) (.inl c):ℝ) = contacts G P Q Z i c := by
  have one : G.Matching (translate G P Q (Z c)) := by
    intro x
    apply card_le_one.mpr
    intro e he a ha
    obtain ⟨le,ie⟩ := G.mem_star.mp he
    obtain ⟨la,ia⟩ := G.mem_star.mp ha
    let e' : G.keptEdges P := ⟨e,translate_sub G P Q _ le⟩
    let a' : G.keptEdges P := ⟨a,translate_sub G P Q _ la⟩
    have eq := ((joined.early e' c).mpr le).trans ((joined.early a' c).mpr la).symm
    exact congrArg Subtype.val (A.proper (v := x) (e := e') (f := a') ie ia eq)
  rw [A.coverage_matching _ _ one (fun x => joined.original x c)]
  exact congrArg (Nat.cast : ℕ → ℝ) (translate_hits G P Q (Z c) i)

theorem fresh_count (joined : Joined G (G.keptEdges P) (D) (U) J d ρ ν O W paint M A f)
    (i : I) (c : Fin p) :
    A.coverage (P.part i) (.inr c) = M.coverage (P.part i) c :=
  M.coverage_of_hit A Function.Embedding.inr joined.fresh (P.part i) c

theorem contact_total (joined : Joined G (G.keptEdges P) (D) (U) J d ρ ν O W paint M A f)
    (dp : 0 < d) (i : I) :
    ((∑ x ∈ P.part i, (G.spanning (D)).deg x : ℕ):ℝ) + (∑ c, contacts G P Q Z i c) =
      density G P d i*d^2 := by
  have total := A.total_real (P.part i)
  rw [Fintype.sum_sum_type] at total
  simp only [initial_count G P Q joined i,fresh_count G P Q joined i,M.total_real] at total
  rw [add_comm,total,← density_eq G P dp]
  simp only [partLoad,G.spanning_deg]

theorem contact_bounds (sc : Attach.Scale p d θ γ η) (pal : r+p = d+2)
    (early : EarlyBounds G P Q Z η) (raw : ContactBounds G P Q Z m γ)
    (paths : (2*(m:ℝ)+4)*(Real.log d)^2 ≤ (d:ℝ)^((7:ℝ)/8))
    (h : Side.Estimates P picked M θ (Side.limit d γ η))
    (joined : Joined G (G.keptEdges P) (D) (U) J d ρ ν O W paint M A f) :
    ContactEstimates G P A picked d γ η := by
  have dp : 0 < d := by
    by_contra! no
    have zero := Nat.eq_zero_of_le_zero no
    have large := sc.large
    rw [zero,Nat.cast_zero,mul_zero] at large
    norm_num at large
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i c
    rw [initial_count G P Q joined]
    exact early.all i c
  · intro i fixed c
    rw [initial_count G P Q joined]
    exact early.ordinary i fixed c
  · intro i pair c
    rw [initial_count G P Q joined]
    refine (raw.paired i pair c).trans (add_le_add le_rfl ?_)
    unfold pathError
    linarith only [paths]
  · intro i hi c
    rw [fresh_count G P Q joined]
    exact (h.selected i hi).1 c
  · intro i hi c
    rw [fresh_count G P Q joined]
    exact h.counts i hi sc.gp (by unfold density; positivity) ((Nat.add_comm _ _).trans pal)
      sc.pal (contact_total G P Q joined dp i) (early.total i) c

end
end MultiTotal.Stage
