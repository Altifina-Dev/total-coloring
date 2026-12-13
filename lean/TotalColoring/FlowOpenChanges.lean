import TotalColoring.FlowOpenTests

/-! Read the three open-path tests after switching. The terminal count
bounds the full sum of absolute changes. Its integrality removes
the rounding of the test threshold. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X A j w θ B}
    {T : (D.menu h).Parameters R} {F : D.Zones b} {H : Transfers V C}
    {Y : I → Finset (Site V C n)}
    {part core : J → Finset V} {width : J → ℝ} {δ : ℝ}

variable {G₀ : SimpleGraph V} {old next : Classes G₀ C}


variable {weight : P → V → ℝ} {θ' ν : ℝ} {K : Trial V C n → Prop}
    (after : D.AfterSwitch h T F H Y (openPaths part core n) (openCount d δ width) old
      weight θ' ν K next)

include after

theorem AfterSwitch.open_colors (x : V) :
    (univ.filter fun c => changed K c x).card < ⌊(Real.log d)^2⌋₊ :=
  after.colors (.inl x) x fun p _ hit => (mem_open_vertex part core n p x).mpr hit

theorem AfterSwitch.open_part (c : C) (i : J) :
    ((part i).filter (changed K c)).card < (2*n+4) * ⌊(Real.log d)^2⌋₊ :=
  after.part (.inr (.inl (c,i))) c (part i) fun p _ col hit =>
    (mem_open_part part core n p c i).mpr ⟨col, hit⟩

omit after [Fintype V] [DecidableEq V] [DecidableEq C] in
private theorem discrepancy_integral (A B : Classes G₀ C) (Q W : Finset V) :
    ∃ k : ℕ, (∑ c, |A.discrepancy Q W c - B.discrepancy Q W c|) = (k:ℝ) := by
  let z (c : C) := ((Q.filter fun x => ¬A.free c x).card : ℤ)
    - (W.filter fun x => ¬A.free c x).card -
    ((Q.filter fun x => ¬B.free c x).card - ((W.filter fun x => ¬B.free c x).card : ℤ))
  refine ⟨∑ c, (z c).natAbs, ?_⟩
  rw [Nat.cast_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp only [Classes.discrepancy, Classes.count, z, Int.cast_sub, Int.cast_natCast,
    sub_sub_sub_cancel_right]

theorem AfterSwitch.open_total (Q W : Finset V) (bal : BalancedSteps D H old Q W)
    (i : J) (pair : core i = Q ∪ W) :
    (∑ c, |next.discrepancy Q W c - old.discrepancy Q W c|) < 4*δ*width i := by
  have cost := after.total Q W bal (.inr (.inr i)) fun p _ hit =>
    (mem_open_core part core n p i).mpr (pair.symm ▸ hit)
  obtain ⟨k, eq⟩ := discrepancy_integral next old Q W
  rw [eq, openCount] at cost
  rw [eq]
  exact lt_of_not_ge fun ge => (Nat.cast_lt.mp cost).not_ge (Nat.ceil_le.mpr ge)

end
end TotalColoring.Oriented.System
