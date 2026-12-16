import MultiShortcut.Match
import MultiShortcut.Cut
import MultiPath.Support
import TotalColoring.Telescope

/-! A matching step from a live vertex uses an actual edge.
The same rounded cut argument applies with the matched vertices
as targets, by the occupancy bound on every core. -/

namespace MultiTotal.Shortcut.Data

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R H Z K U : Finset E}
    {A B : I → Finset V} {S O X : Finset V} {home : V → Option I}
    {γ u L N n k α β b a L₀ : ℝ} {μ d : ℕ}
    (h : Data G R A B S d γ u L μ)

local notation "Q" => reserve A B (actual G R u)
local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C" => (fun i => A i ∪ B i)

include h

theorem support (U : Finset E) :
    ∀ x ∈ S, ∀ y ∉ matched G U, matching G U A B x y = 0 := by
  intro x hx y hy
  have empty : U ∩ G.bundle x y = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hit,edge⟩ := mem_inter.mp he
    simp only [Graph.bundle,mem_filter,mem_univ,true_and] at edge
    exact hy (mem_matched.mpr ⟨e,G.mem_star.mpr ⟨hit,edge.2.2⟩⟩)
  rw [matching,Matrix.add_apply,clique_outside A B _ _ (h.zones.out x hx),add_zero,
    matchMatrix,Matrix.add_apply,short_outside A B _ (h.zones.out x hx),add_zero,
    actual_apply,empty,card_empty,Nat.cast_zero,zero_div]

theorem occupied_cut (w : Window (C) (Q) S S X home d N n k μ l₀ β b)
    (tr : Transfer G H Z K R S O (C) (Q) d μ N k β α γ u)
    (p : Comparison G R H (C) X home d u N n l₀)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*b*d)
    (Y : Finset V) (size : (Y.card:ℝ) ≤ n*d) (many : k*d ≤ ((Y ∩ matched G U).card:ℝ)) :
    β*d ≤ cut (Q) Y := by
  have window : Window (C) (Q) S (matched G U) X home d N n k μ l₀ β b := by
    refine ⟨w.dp,w.mp,w.lp,w.bn,w.first,w.second,w.third,w.fourth,w.large,?_,?_,
      w.assigned,w.sep,w.heavy⟩
    · exact fun x _ => or_iff_not_imp_left.mpr (h.zones.cover x)
    · intro i
      rw [card_matched]
      exact occ i
  exact h.edge_cut window tr p Y size many

theorem expand (cuts : ∀ Y : Finset V, (Y.card:ℝ) ≤ n*d →
      k*d ≤ ((Y ∩ matched G U).card:ℝ) → β*d ≤ cut (Q) Y)
    (ap : 0 < a) (np : 0 < n) (bp : 0 < β) (kp : 0 ≤ k)
    (scale : 2 ≤ a*(n*d)) (lp : 0 < L₀) (ls : n*d*(4*L₀) < (a*(β*d))^2) :
    Expansion S (matched G U) (matching G U A B) (Q) (100*(μ:ℝ)/(γ*d)) a
      (n*d) (β*d) (k*d) L₀ :=
  ⟨ap,mul_pos np h.dp,mul_pos bp h.dp,mul_nonneg kp h.dp.le,scale,lp,ls,
    h.cap,h.support U,cuts⟩

end
end MultiTotal.Shortcut.Data
