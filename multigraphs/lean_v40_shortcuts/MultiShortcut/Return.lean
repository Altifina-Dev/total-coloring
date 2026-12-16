import MultiShortcut.Cut
import MultiShortcut.Tests
import MultiShortcut.Diagonal
import MultiWalk.Importance

/-! No matching is needed for the return estimate. The cut test
uses only live vertices, and the same reserve determines the
additional tests and both powers of the matrix. -/

namespace MultiTotal.Shortcut.Data

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R H Z K : Finset E}
    {A B : I → Finset V} {S O X : Finset V} {home : V → Option I}
    {γ u L N n k α β b ε t l : ℝ} {μ d : ℕ}
    (h : Data G R A B S d γ u L μ)

local notation "Q" => reserve A B (actual G R u)
local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C" => (fun i => A i ∪ B i)
local notation "g" => (γ/(μ:ℝ))
local notation "E₀" => assign S (coreMass G R A B u) ε
local notation "h₀" => duration g ((t*β)^2/(16*n))

include h

theorem normalized (x y : V) : (Q) x y ≤ 100 / (g*d) := by
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr h.mp
  have dp := h.dp
  have gp := h.gp
  exact (h.cap x y).trans_eq (by field_simp)

set_option maxHeartbeats 1500000 in
theorem returns (w : Window (C) (Q) S S X home d N n k μ l₀ β b)
    (tr : Transfer G H Z K R S O (C) (Q) d μ N k β α γ u)
    (p : Comparison G R H (C) X home d u N n l₀)
    (lp : 0 < l) (tp : 0 < t) (en : 0 ≤ ε) (enough : 4/t ≤ n)
    (budget : t + 2*(100/g)^2*k + 200*(n/l₀)*ε/g ≤ 1/l)
    (x : V) (hx : x ∈ S) (plain : (E₀) x = none) :
    ((Q) ^ (2*h₀)) x x ≤ 1/(l*d) := by
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr h.mp
  have one : (1:ℝ) ≤ μ := w.mp
  have a : 2.5 * β ≤ k := by
    linarith only [w.third,tr.bp,mul_le_mul_of_nonneg_right one tr.bp.le]
  exact Shortcut.diagonal h.rows.1 S A B h.zones.ab h.zones.dis h.single h.ratio h.pair
    (fun y => or_iff_not_imp_left.mpr (h.zones.cover y)) w.lp h.dp tr.bp
    (div_pos h.gp mp) lp tp en a enough budget h.large_core h.normalized
    (h.edge_cut w tr p) x (h.plain hx plain)

theorem weight_le (w : Window (C) (Q) S S X home d N n k μ l₀ β b)
    (tr : Transfer G H Z K R S O (C) (Q) d μ N k β α γ u)
    (p : Comparison G R H (C) X home d u N n l₀)
    (lp : 0 < l) (tp : 0 < t) (en : 0 ≤ ε) (enough : 4/t ≤ n)
    (budget : t + 2*(100/g)^2*k + 200*(n/l₀)*ε/g ≤ 1/l)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    importance (Q) (E₀) d h₀ g l x y ≤ 1 :=
  importance_le h.rows.1 (Nat.cast_pos.mp h.dp) (div_pos h.gp (Nat.cast_pos.mpr h.mp))
    lp h.normalized (h.returns w tr p lp tp en enough budget) hx hy

end
end MultiTotal.Shortcut.Data
