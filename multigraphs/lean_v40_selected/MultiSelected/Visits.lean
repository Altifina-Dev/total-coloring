import MultiSelected.Waiting
import TotalColoring.SwitchCounts
import TotalColoring.FlowOpenTests

/-! Raw path counts on the simultaneous realization, before applying
the named matching switches. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Multilink G X A j w θ B}
    {T : (D.multiMenu h).Parameters R} {F : D.Zones b} {H : Transfers V C}
    {Y : I → Finset (Site V C n)}
    {part core : J → Finset V} {width : J → ℝ} {δ ν : ℝ} {K : Trial V C n → Prop}
    {ends : C → Finset V} {weight : P → V → ℝ}

structure VisitCounts (part core : J → Finset V) (width : J → ℝ) (δ : ℝ)
    (d : ℕ) (K : Trial V C n → Prop) : Prop where
  colors : ∀ x, ((univ.filter fun c => changed K c x).card : ℝ) ≤ (Real.log d)^2
  visits : ∀ i c,
    ((univ.filter fun p => K p ∧ p.1 = c ∧ ¬Disjoint (System.visits p) (part i)).card : ℝ)
      ≤ (Real.log d)^2
  vertices : ∀ i c, ((part i).filter (changed K c)).card < (2*n+4)*⌊(Real.log d)^2⌋₊
  total : ∀ i, ((univ.filter fun p => K p ∧ p.2.2.1 ∈ core i).card : ℝ) < 4*δ*width i

set_option maxHeartbeats 1400000 in
theorem MultiRun.counts (run : D.MultiRun h T F H Y (openPaths part core n)
    (openCount d δ width) ends weight ν θ K) :
    VisitCounts part core width δ d K := by
  obtain ⟨_,table,z,keep,rfl,_,good,_⟩ := run
  have le : (⌊(Real.log d)^2⌋₊ : ℝ) ≤ (Real.log d)^2 := Nat.floor_le (sq_nonneg _)
  constructor
  · intro x
    exact (Nat.cast_le.mpr (changed_colors_lt good (.inl x) x
      (fun p _ hx => (mem_open_vertex part core n p x).mpr hx)).le).trans le
  · intro i c
    exact (Nat.cast_le.mpr (retained_card_lt good (.inr (.inl (c,i)))
      (fun p => p.1 = c ∧ ¬Disjoint (visits p) (part i))
      (fun p _ hx => (mem_open_part part core n p c i).mpr hx)).le).trans le
  · intro i c
    exact changed_vertices_lt good (.inr (.inl (c,i))) c (part i)
      (fun p _ eq hx => (mem_open_part part core n p c i).mpr ⟨eq,hx⟩)
  · intro i
    exact Nat.lt_ceil.mp (retained_card_lt good (.inr (.inr i)) (fun p => p.2.2.1 ∈ core i)
      (fun p _ hx => (mem_open_core part core n p i).mpr hx))

end
end TotalColoring.Oriented.System
