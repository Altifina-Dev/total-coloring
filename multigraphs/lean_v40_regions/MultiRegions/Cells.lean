import MultiRegions.Base
import MultiShortcut.Cut

/-! Included grouped cores may have representatives with
empty preimages. Include their entire blocks and keep the
ordinary vertices outside the included cores. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical Division Walk Shortcut
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {C : Grouping P J} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ}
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
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "Q₀" => Shortcut.reserve (A₀) (B₀) (actual (G₀) (R₀) u)

variable (C G) (Y : Finset ↥(vertices C G N d))

def cells : Finset J := univ.filter fun i => (C₀) (.inl i) ⊆ Y

omit [DecidableEq V] in
theorem mem_cells (i : J) : i ∈ cells C G Y ↔ (C₀) (.inl i) ⊆ Y := by
  simp only [cells,mem_filter,mem_univ,true_and]

omit [DecidableEq V] in
theorem cells_le :
    (cells C G Y).card ≤ (included (C₀) Y).card :=
  card_le_card_of_injOn Sum.inl
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩) Sum.inl_injective.injOn

omit [Fintype J] in
theorem map_core (N d : ℕ) (i : J) :
    cores C G N d (.inl i) = (C.body i).map (orig C G N d) := by
  rw [Grouping.body,map_union]
  rfl

variable {C G} (B)

omit [Fintype J] in
theorem project_core (x : ↥T) (i : J) :
    B.project x.val ∈ B.block (U₀) i ↔ x ∈ (C₀) (.inl i) := by
  rw [map_core]
  constructor
  · intro hx
    obtain ⟨u,_,eq⟩ := mem_map.mp hx
    obtain ⟨y,hy,eq',_⟩ := (B.rep_iff i u _).mp eq.symm
    exact mem_map.mpr ⟨y,hy,Subtype.ext eq'.symm⟩
  intro hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact (B.preimage i y).mpr hy

def compressed :=
  (cells C G Y).biUnion (B.block (U₀)) ∪
    (Y \ (cells C G Y).biUnion (fun i => (C₀) (.inl i))).image (f)

theorem compressed_size
    (fit : ∀ i, (B.block (U₀) i).card ≤ (C.body i).card) :
    (compressed B Y).card ≤ Y.card := by
  let X := cells C G Y
  let D (i : J) := (C₀) (.inl i)
  have sep : (X : Set J).PairwiseDisjoint D :=
    fun i _ j _ ne => (zones C G N d).dis _ _ (fun h => ne (Sum.inl.inj h))
  have sub : X.biUnion D ⊆ Y := by
    intro x hx
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
    exact (mem_cells C G Y i).mp hi mem
  have count : (X.biUnion (B.block (U₀))).card ≤ (X.biUnion D).card := by
    rw [card_biUnion sep]
    refine (card_biUnion_le).trans (sum_le_sum fun i _ => ?_)
    dsimp only [D]
    rw [map_core,card_map]
    exact fit i
  exact (card_union_le _ _).trans ((Nat.add_le_add count card_image_le).trans_eq
    (by rw [Nat.add_comm,card_sdiff_add_card_eq_card sub]))

end
end MultiTotal.Regions
