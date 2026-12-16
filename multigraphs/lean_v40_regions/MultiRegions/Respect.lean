import MultiRegions.Fibers
import MultiRegions.High

/-! A rounded set is tested by Proposition 14.3. High exterior
vertices follow their assigned cells. The residual set can
therefore be restricted to the ordinary points of the plan. -/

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

variable (Y : Finset ↥(vertices C G N d))
    (whole : ∀ i, cores C G N d i ⊆ Y ∨ Disjoint (cores C G N d i) Y)
    (placed : ∀ x ∈ high R, ∀ i, home R x = some i → (x ∈ Y ↔ cores C G N d i ⊆ Y))

include whole placed in
theorem respect (x : B.Point (U₀)) (i : J) (eq : R.plan.cell x = some i) :
    x ∈ compressed B Y ↔ i ∈ cells C G Y := by
  by_cases hw : x ∈ R.plan.W
  · obtain ⟨y,_,rfl⟩ := high_outside R hw
    have e : B.project (.inl y : V ⊕ C.Aux G N d) ∈ compressed B Y ↔ orig C G N d y ∈ Y := by
      rw [exact_preimage B Y whole]
      exact ⟨fun ⟨z,hz,h⟩ => (show z = orig C G N d y from Subtype.ext h) ▸ hz,
        fun h => ⟨_,h,rfl⟩⟩
    rw [e,mem_cells]
    exact placed _ ((mem_high R _).mpr hw) (.inl i) ((home_eq R _ i).mpr eq)
  have ix := (other_cell R x hw).symm.trans eq
  rw [mem_compressed]
  refine ⟨?_,fun h => .inl ⟨i,h,ix⟩⟩
  rintro (⟨j,hj,h⟩|⟨y,hy,rfl⟩)
  · exact (Option.some.inj (h.symm.trans ix)) ▸ hj
  have hit := (project_core B y i).mp ((B.mem_block _ _).mpr ix)
  exact (mem_cells C G Y i).mpr ((whole (.inl i)).resolve_right fun dis =>
    disjoint_left.mp dis hit hy)

include whole placed in
theorem region_eq :
    Entry.region R.plan (cells C G Y) (compressed B Y ∩ R.plan.X) = compressed B Y := by
  ext x
  simp only [Entry.region,mem_union,mem_filter,mem_univ,true_and,mem_inter]
  constructor
  · rintro (⟨i,hi,eq⟩|h)
    · exact (respect R Y whole placed x i eq).mpr hi
    exact h.1
  intro hx
  cases eq : R.plan.cell x with
  | none => exact .inr ⟨hx,(R.plan.cells _).mp eq⟩
  | some i => exact .inl ⟨i,(respect R Y whole placed x i eq).mp hx,rfl⟩

end
end MultiTotal.Regions
