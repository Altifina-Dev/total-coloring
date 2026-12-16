import MultiRegions.Base
import MultiShortcut.Cut

/-! Only high exterior vertices have to be placed with a
specified grouped core. Their preimages are live singletons. -/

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

local notation "Q₀" => Shortcut.reserve (A₀) (B₀) (actual (G₀) (R₀) u)

section
variable {U F : Type} [Fintype U] [DecidableEq F] {H : Graph (V ⊕ U) F}
    {X : Finset F} {D : Support C G H X d} (W : Setup B D p)

theorem high_outside {x : B.Point U} (hx : x ∈ W.plan.W) :
    ∃ y, P.exterior y ∧ B.project (.inl y) = x :=
  (B.mem_exterior _).mp (W.planned.outer hx)

theorem other_cell (x : B.Point U) (hx : x ∉ W.plan.W) :
    W.plan.cell x = B.ix x := W.planned.cell x hx

end

def high := (S₀).filter fun x => B.project x.val ∈ R.plan.W

def home (x : ↥T) : Option (Core C) :=
  (R.plan.cell (B.project x.val)).map Sum.inl

theorem mem_high (x : ↥T) : x ∈ high R ↔ B.project x.val ∈ R.plan.W := by
  refine ⟨fun h => (mem_filter.mp h).2,fun hx => mem_filter.mpr ⟨?_,hx⟩⟩
  obtain ⟨y,hy,eq⟩ := high_outside R hx
  have hy' := exterior_live C G N d y hy
  have off := ((mem_live C G N d _).mp hy').2
  have eq' : x = orig C G N d y := Subtype.ext (B.isolated off _ eq.symm)
  exact eq'.symm ▸ hy'

theorem high_out (i : Core C) : Disjoint (high R) ((C₀) i) :=
  disjoint_left.mpr fun x hx => (zones C G N d).out x (mem_filter.mp hx).1 i

theorem high_assigned (x : ↥T) (hx : x ∈ high R) : ∃ i, home R x = some i := by
  have off : B.project x.val ∉ R.plan.X :=
    fun h => disjoint_left.mp R.plan.sep h ((mem_high R x).mp hx)
  unfold home
  cases eq : R.plan.cell (B.project x.val) with
  | none => exact (off ((R.plan.cells _).mp eq)).elim
  | some i => exact ⟨.inl i,rfl⟩

theorem home_eq (x : ↥T) (i : J) :
    home R x = some (.inl i) ↔ R.plan.cell (B.project x.val) = some i := by
  unfold home
  cases R.plan.cell (B.project x.val) <;> simp

end
end MultiTotal.Regions
