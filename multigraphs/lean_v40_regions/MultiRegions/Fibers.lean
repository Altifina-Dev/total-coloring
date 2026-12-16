import MultiRegions.Cells

/-! Taking complete representative blocks preserves membership
at every point of the padded host, including at the vertices
deleted before starting the walk. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical Division Walk Shortcut
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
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

variable (B) (Y : Finset ↥(vertices C G N d))

theorem mem_compressed (x : B.Point (U₀)) :
    x ∈ compressed B Y ↔
      (∃ i ∈ cells C G Y, B.ix x = some i) ∨ ∃ y ∈ Y, B.project y.val = x := by
  rw [compressed,mem_union,mem_biUnion]
  constructor
  · rintro (⟨i,hi,hx⟩|hx)
    · exact .inl ⟨i,hi,(B.mem_block _ _).mp hx⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact .inr ⟨y,(mem_sdiff.mp hy).1,rfl⟩
  rintro (⟨i,hi,hx⟩|⟨y,hy,rfl⟩)
  · exact .inl ⟨i,hi,(B.mem_block _ _).mpr hx⟩
  by_cases mem : y ∈ (cells C G Y).biUnion (fun i => (C₀) (.inl i))
  · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp mem
    exact .inl ⟨i,hi,(project_core B y i).mpr hx⟩
  exact .inr (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,mem⟩,rfl⟩)

theorem exact_preimage
    (whole : ∀ i, (C₀) i ⊆ Y ∨ Disjoint ((C₀) i) Y) (x : V ⊕ C.Aux G N d) :
    B.project x ∈ compressed B Y ↔ ∃ y ∈ Y, y.val = x := by
  rw [mem_compressed]
  refine ⟨?_,fun ⟨y,hy,eq⟩ => .inr ⟨y,hy,congrArg B.project eq⟩⟩
  by_cases onCore : C.inside x
  · obtain ⟨i,y,hy,rfl⟩ := onCore
    have mem : orig C G N d y ∈ (C₀) (.inl i) := by
      rw [map_core]
      exact mem_map.mpr ⟨y,hy,rfl⟩
    have ix : B.ix (B.project (.inl y : V ⊕ C.Aux G N d)) = some i :=
      (B.mem_block _ _).mp ((B.preimage i y).mpr hy)
    rintro (⟨i',hi,eq⟩|⟨x,hx,eq⟩)
    · have h := Option.some.inj (eq.symm.trans ix)
      subst i'
      exact ⟨_,(mem_cells C G Y i).mp hi mem,rfl⟩
    have hit := (project_core B x i).mp ((B.mem_block _ _).mpr ((congrArg B.ix eq).trans ix))
    have sub := (whole (.inl i)).resolve_right fun dis => disjoint_left.mp dis hit hx
    exact ⟨_,sub mem,rfl⟩
  rintro (⟨i,_,eq⟩|⟨y,hy,eq⟩)
  · rw [B.outside onCore] at eq
    contradiction
  exact ⟨y,hy,B.isolated onCore _ eq⟩

end
end MultiTotal.Regions
