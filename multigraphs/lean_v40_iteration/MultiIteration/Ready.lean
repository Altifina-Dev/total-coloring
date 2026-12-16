import MultiIteration.BaseTests
import MultiIteration.Family
import MultiIteration.Window
import MultiTransition.CellSupply
import MultiRestore.Install

/-! The entire family of tests is fixed before a stage is split
into temporary factors. It covers both the selection and the
directed erasures of that same stage. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Transition Restore

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] [Fintype J] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    [DecidableEq J] [Fintype I]

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

def completeTests (T : Frame P C) (A : Finset E) (L Z : I → Finset V)
    (H : Finset (Finset V)) :=
  withParts P H ∪ tests G (P.X ∪ P.W) (tasks T A L Z H) T.D

omit [DecidableEq J] [Fintype E] in
theorem complete_sub (T : Frame P C) (A : Finset E) (L Z : I → Finset V)
    (H : Finset (Finset V)) : H ⊆ completeTests T A L Z H :=
  (withParts_sub P H).trans subset_union_left

omit [DecidableEq J] [Fintype E] in
theorem complete_part (T : Frame P C) (A : Finset E) (L Z : I → Finset V)
    (H : Finset (Finset V)) (i : J) (c : Bool) : part P i c ∈ completeTests T A L Z H :=
  mem_union_left _ (withParts_mem P H i c)

structure Ready (T : Frame P C) (L Z : I → Finset V) (w : I → ℝ)
    (A : Finset E) (H : Finset (Finset V)) (g j N a : ℕ) : Prop where
  fam : Family G (A ∩ T.A) (P.X ∪ P.W) (tasks T A L Z H) T.D N T.μ g (a+4)
  tests : T.Tests (a+4+2) N (completeTests T A L Z H) (localTests P A) (cutTests P A j)
  stars : Stars P A (localTests P A)
  cut : ∀ B : Finset J, B.Nonempty → B.card ≤ j → Joined P B → boundary P A B ∈ cutTests P A j
  pads : Switch.Pads G (A ∩ T.A) (P.X ∪ P.W) L Z (fun _ => A ∩ (T.A \ T.virtual))
    w (tasks T A L Z H) (completeTests T A L Z H) T.D N
  one : ∀ x ∈ P.X ∪ P.W, {x} ∈ completeTests T A L Z H

set_option maxHeartbeats 600000 in
theorem ready [Fintype C] (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (u : Working T L Z A O S g i j l N b η z)
    (r : Window T A g i j l N b η z) :
    Ready T L Z w A H g j N a := by
  have cap (x : V) := (r.cap x).trans r.gd
  have size := group_card T h.s h.sc.first h.groups
  have le : 2 ≤ a := by have := h.exponent; omega
  have fam := task_family h.shore h.tests u.tr r.ground r.en r.gp r.gd
    (u.ok.mono subset_union_left) h.sc.big h.sc.wide le size (group_volume A h.lay) (double h.s)
  have cut := cell_tests A h.lay h.s h.sc.first h.groups h.ground u.stock
    h.shore.left h.shore.right u.full r.past u.past cap h.sc.jd
  obtain ⟨base,stars,cuts⟩ := base_tests T A h.tests h.exponent h.sc.pd h.sc.jd h.s.np
    h.sc.big h.v.size u.mult size cap cut
  have sub := complete_sub T A L Z H
  exact ⟨fam,install h.sc.big h.s.np h.v.size fam base,stars,cuts,
    task_pads A h.shore h.tests h.lay.pad sub,fun x hx => sub (h.tests.one x hx)⟩

end
end MultiTotal.Iteration
