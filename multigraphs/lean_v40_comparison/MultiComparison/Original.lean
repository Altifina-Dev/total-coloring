import MultiComparison.Parts
import MultiComparison.Cuts
import MultiComparison.Low
import MultiComparison.Cap

/-! The original comparisons in one host. The density gap is
taken from the same extraction as the enlarged cores. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] (H : Graph U B)

variable {T H} {c : C} {I : Finset J} {X : Finset V}
    [Fintype B] [DecidableRel H.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    [Fintype E] [Fintype J] {j : ℕ} {b η : ℝ}
    {Y : H.Extraction T.D n N m α r a β γ} {L : Y.later.Tests}


structure Geometry (T : Frame P C) (Y : H.Extraction T.D n N m α r a β γ) (L : Y.later.Tests)
    (j : ℕ) (η : ℝ) : Prop where
  trace : ∀ c : C, ∃ Z : T.Trace H c, Z.Parts Y L
  size : ∀ i, (T.D:ℝ) / (2 * T.μ) ≤ T.size i
  parity : ∀ i, ((T.layer T.A T.D).B i).card % 2 = T.size i % 2
  total : ∀ i, (∑ x ∈ (T.layer T.A T.D).B i, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2
  light : ∀ I : Finset J, I.card ≤ 4*T.μ → ∀ x ∈ P.X, x ∉ T.pad →
    links G T.A x ((T.layer T.A T.D).reps I) ≤ 0.75*T.D
  bound : T.n ≤ N*T.D
  hroom : 11*(j:ℝ)*T.μ*η*T.D ≤ T.h
  croom : 13*(j:ℝ)*T.μ*η*T.D ≤ T.cap
  low : (T.μ:ℝ)*T.h ≤ 0.01*T.D
  wide : T.wide * T.μ ≤ β * (0.001*T.D)
  few : γ * T.μ ≤ 0.004

theorem Geometry.original (s : T.Geometry Y L j η) (o : T.Ground j b η)
    (degree : H.delta = T.D) (reg : ∀ x, H.deg x = T.D) (bp : 0 < β) (odd : H.OddCuts) :
    T.Original := by
  have high := o.assigned_bound s.total
  have tall := o.original_high high s.hroom
  refine ⟨s.size,tall,o.original_cap high s.total s.croom,o.low_links s.light tall s.low,?_,?_⟩
  · intro I X r many
    obtain ⟨c,same⟩ := o.one_copy r
    obtain ⟨Z,hz⟩ := s.trace c
    have mp := Nat.cast_pos (α := ℝ) |>.mpr o.mp
    have few : γ*T.D/4 ≤ (X.card:ℝ) := by
      apply (mul_le_mul_iff_right₀ mp).mp
      linarith only [many,mul_le_mul_of_nonneg_right s.few (Nat.cast_nonneg (α := ℝ) T.D)]
    have live : 0 < X.card := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at many
      linarith only [many,Nat.cast_pos (α := ℝ) |>.mpr o.dp]
    exact Z.density_cut r same o.dp reg bp s.wide many o.mp
      (hz.density r same s.bound few live)
  · intro I X r h
    obtain ⟨c,same⟩ := o.one_copy r
    obtain ⟨Z,_⟩ := s.trace c
    exact Z.odd_cut r same s.parity o.dp degree odd h

theorem Geometry.of_index (s : T.Geometry Y L j η) (o : T.Ground j b η)
    (degree : H.delta = T.D) (reg : ∀ x, H.deg x = T.D) (bp : 0 < β)
    (index : H.index ≤ T.D+1) : T.Original :=
  s.original o degree reg bp
    (H.odd_cuts_of_index (fun x => (reg x).trans degree.symm) (degree.symm ▸ index))

end
end MultiTotal.Division.Frame
