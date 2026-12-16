import MultiAssemble.Application
import MultiAssemble.ExteriorColors

/-! The second family of retained graphs. The walk length and
density are read from the same extraction as the palette. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Assemble TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "η" => 3*Selection.rate N n
local notation "C" => Fin r ⊕ Fin p


variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}
    {v u : V → (Fin r ⊕ Fin p)}
    (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ (a/4/20) c.θ (3*Selection.rate N n))
    (ch : Assemble.Choices a q) (large : Assemble.Large N J D a z q)
    (width : 100*z ≤ a/400) (mu : G.mu ≤ 2) (all : X.AllColors c q A f v u)
    (zp : 0 < z) (sz : MultiTotal.Typed.Size N D (z^2) c.ρ)
    (tiny : ∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (z^2) c.ρ)

include concl reg sc ch large width mu all zp sz tiny

set_option maxHeartbeats 6000000 in
theorem later_application (e : (C) ≃ Fin (D+2)) (s : X.later.cores) :
    ∃ r : CoreScale, (X.later.core (T) s (Assemble.palette A v u e)).Ready theorem_2_4 r := by
  let i := X.later.left s
  let k := X.later.pair i
  let j := (X.later.data s).j
  let L := (X.later.data s).L
  let m := max ((P).part (.inr i)).card ((P).part (.inr k)).card
  let K := X.later.core (T) s (Assemble.palette A v u e)
  have size : (((P).part (.inr i)).card:ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _)
  obtain ⟨left,right⟩ := X.later.nonempty (T) s
  rcases concl.2.2.1 s (D+2) (Assemble.palette A v u e) with ⟨test,walks⟩ |
    ⟨skip,ll,lh,jh,odd,walks⟩
  · have target : X.targetPart c (.inr i) := (X.later_target c i).mpr test
    have low := (X.slot_size c concl reg sc (.inr i) target).1.trans size
    refine ⟨base,Assemble.application G (P) (.inr i) (Slots.palette A v u) e base mu
      left right (base_room ch large width low) (X.target_bounds c all zp _ target)
      (X.target_bounds c all zp _ (X.target_opposite c _ target)) ?_⟩
    exact walks
  · have eq : k.val.1 = s := X.later.pair_core i
    have other : ¬(T).test k.val.1 := by rwa [eq]
    have low := (X.typed_geometry c s skip mu sz.large sc.tiny).left.1.trans size
    have jl : 3 ≤ j := ll.trans lh
    have room := type_room ch large (tiny j jl) jl jh ll lh odd low
    have b := X.type_bounds c all k other
    rw [eq] at b
    refine ⟨Assemble.scale j L jl odd ll,Assemble.application G (P) (.inr i) (Slots.palette A v u)
      e (Assemble.scale j L jl odd ll) mu left right room (X.type_bounds c all i skip) b ?_⟩
    intro _ x y h
    change 1/(j:ℝ)*(K.shape.size:ℝ)^(L-1) ≤ (K.graph.namedWalkCount L x y:ℝ)
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact walks x y h

end
end MultiTotal.Graph.Extraction
