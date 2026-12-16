import MultiRegions.Heavy
import MultiRegions.Cells

/-! No target in the live set belongs to a mixed core.
Representatives, including unused ones, fit in the original
cores by the bound on each of the two shores. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical Division Walk Shortcut
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

variable {ξ t η b L γ α β u n l a : ℝ}

local notation "G₀" => expanded C G Q
local notation "R₀" => reserved C G Q O
local notation "A₀" => A C G N d
local notation "B₀" => Physical.B C G N d
local notation "S₀" => live C G N d
local notation "C₀" => cores C G N d
local notation "H₀" => reserved C G Q univ
local notation "T" => vertices C G N d
local notation "U₀" => C.Aux G N d
local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "Q₀" => Shortcut.reserve (A₀) (B₀) (actual (G₀) (R₀) k)

omit [Fintype J] in
theorem fit (p₀ : Data (G₀) (R₀) (A₀) (B₀) (S₀) d γ k L μ)
    (cap : ∀ i w, ((B.shore (U₀) i w).card:ℝ) ≤ b*d)
    (small : 2*b ≤ l₀) (i : J) : (B.block (U₀) i).card ≤ (C.body i).card := by
  have large := p₀.large_core (.inl i)
  change 8*l₀*d ≤ (((C₀) (.inl i)).card:ℝ) at large
  rw [map_core,card_map] at large
  have h := add_le_add (cap i true) (cap i false)
  simp only [B.card_shore,Bool.false_eq_true,↓reduceIte] at h
  have mp := p₀.mp
  rw [B.card_block,← Nat.cast_le (α := ℝ),Nat.cast_add]
  linarith only [h,large,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d),
    show (0:ℝ) ≤ l₀*d by positivity]

theorem window (h : Entry.Reserved R.frame O k N j z)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (p₀ : Data (G₀) (R₀) (A₀) (B₀) (S₀) d γ k L μ)
    (bn : 0 ≤ b) (first : n+67*(μ:ℝ)*β ≤ N)
    (second : n+67*(μ:ℝ)*β ≤ 8*n) (third : 67*(μ:ℝ)*β ≤ a/4)
    (fourth : 2*b*(n/l₀) ≤ a/4) :
    Window (C₀) (Q₀) (S₀) (S₀) (high R) (home R) d N n a μ l₀ β b := by
  have mp := p₀.mp
  refine ⟨p₀.dp,by exact_mod_cast Nat.one_le_of_lt mp,by positivity,bn,
    first,second,third,fourth,p₀.large_core,fun _ hx => .inl hx,?_,
    high_assigned R,high_out R,heavy_high R pads h p₀⟩
  intro i
  have dis : Disjoint ((C₀) i) (S₀) :=
    disjoint_left.mpr fun x hx hy => p₀.zones.out x hy i hx
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,Nat.cast_zero]
  positivity

end
end MultiTotal.Regions
