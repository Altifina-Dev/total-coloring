import MultiShortcut.Data
import MultiShortcut.Transfer
import MultiShortcut.Rounded

/-! The edge cut for both choices of the target set. Only sets
that respect the home assignment enter the two comparison estimates. -/

namespace MultiTotal.Shortcut

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R H Z K : Finset E}
    {A B : I → Finset V} {S W O X : Finset V} {home : V → Option I}
    {γ u L N n k α β b : ℝ} {μ d : ℕ}

structure Comparison (G : Graph V E) (R H : Finset E) (C : I → Finset V)
    (X : Finset V) (home : V → Option I) (d : ℕ) (u N n l : ℝ) : Prop where
  compare : ∀ Y : Finset V, (Y.card:ℝ) ≤ N*d →
    (∀ i, C i ⊆ Y ∨ Disjoint (C i) Y) →
    (∀ x ∈ X, ∀ i, home x = some i → (x ∈ Y ↔ C i ⊆ Y)) →
    ((included C Y).card:ℝ) ≤ n/l →
    |Factor.count G R Y - u/d * Factor.count G H Y| ≤ 4*N*(d:ℝ)^((7:ℝ)/4) ∧
    |(∑ x ∈ Y, ((G.star R x).card:ℝ)) -
      u/d * (∑ x ∈ Y, ((G.star H x).card:ℝ))| ≤ (d:ℝ)^((7:ℝ)/4)

namespace Data

variable (h : Data G R A B S d γ u L μ)

local notation "Q" => reserve A B (actual G R u)
local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C" => (fun i => A i ∪ B i)

include h

theorem single (i : I) (ord : B i = ∅) (x : V) (hx : x ∈ A i)
    (y : V) (hy : y ∈ A i) (ne : x ≠ y) : 0.99 ≤ ((A i).card:ℝ)*(Q) x y := by
  have p := h.link (i := i) (x := x) (y := y) (Or.inr (Or.inr ⟨ord,hx,hy,ne⟩))
  have eq : width (A i) (B i) = (A i).card := by simp [width,ord]
  rwa [eq] at p

theorem pair (i : I) (x : V) (hx : x ∈ A i) (y : V) (hy : y ∈ B i) :
    0.99 ≤ width (A i) (B i)*(Q) x y := h.link (i := i) (Or.inl ⟨hx,hy⟩)

omit [Fintype I] in
theorem large_core (i : I) : 8*l₀*d ≤ ((A i ∪ B i).card:ℝ) :=
  (h.size i).trans (max_le (Nat.cast_le.mpr (card_le_card subset_union_left))
    (Nat.cast_le.mpr (card_le_card subset_union_right)))

theorem edge_cut (w : Window (C) (Q) S W X home d N n k μ l₀ β b)
    (tr : Transfer G H Z K R S O (C) (Q) d μ N k β α γ u)
    (p : Comparison G R H (C) X home d u N n l₀)
    (U : Finset V) (small : (U.card:ℝ) ≤ n*d) (many : k*d ≤ ((U ∩ W).card:ℝ)) :
    β*d ≤ cut (Q) U := by
  by_contra! low
  obtain ⟨Y,area,whole,placed,number,live,cheap⟩ := Shortcut.rounded h.rows.1 A B
    h.zones.ab h.zones.dis h.single h.ratio h.pair w U small many low
  obtain ⟨close,total⟩ := p.compare Y area whole placed number
  exact tr.no_small Y area whole live cheap close total

end Data
end
end MultiTotal.Shortcut
