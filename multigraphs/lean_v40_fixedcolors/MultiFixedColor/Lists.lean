import MultiFixedColor.ListEstimates
import MultiFixedColor.Bounds
import MultiAssemble.Application
import MultiAssemble.Exterior

/-! Apply the prescribed palette theorem to both families of retained
graphs. The fixed extraction supplies the required walk counts.
The completions preserve all vertex colors and all kept edge colors. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection FixedColor
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r μ : ℕ} {α q : ℕ → ℝ} {β γ w a t ε : ℝ} (X : G.Extraction D n N J α w a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}
    {v u : V → (Fin r ⊕ Fin p)}
    (concl : X.FixedConclusions c t ε)
    (ch : FixedColor.Choices μ t a q) (large : FixedColor.Large μ N J D t a w q)
    (width : 100*w ≤ a/400) (mu : G.mu ≤ μ) (all : X.AllColors c q A f v u)
    (wp : 0 < w)
    (tiny : ∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (w^2) c.ρ)

include concl ch large width mu all wp

set_option maxHeartbeats 1500000 in
theorem fixed_first_ready (e : (C) ≃ Fin (D+2)) (S : Finset V) (hs : S ∈ X.A) :
    ∃ r : CoreScale, (G.first_retain S (fun x => Assemble.palette A v u e x.val)).Ready
      theorem_2_4 r := by
  obtain ⟨order,_,walk⟩ := concl.1.2 S hs
  have room := base_room ch large width order
  let i : ↥X.A ⊕ X.later.idx := .inl ⟨S,hs⟩
  have first : X.targetPart c i := X.first_target c ⟨S,hs⟩
  have kept : G.retainedPart (P) i = G.inside S := G.retained_ordinary (P) i rfl
  have h := X.target_bounds c all wp i first
  refine ⟨_,G.first_ready S (Slots.palette A v u) e theorem_2_4 (listBase ch.mult ch.tp) mu
    room.order ?_ (h.even rfl) ?_ (fun l => (h.missing l).trans room.col) ?_⟩
  · intro x hx
    rw [← kept]
    exact h.sizes x hx
  · intro x hx
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact (h.rows x hx).trans room.row
  · intro _ x y _
    exact walk (D+2) (fun x => Assemble.palette A v u e x.val) x y

include tiny

set_option maxHeartbeats 6000000 in
theorem fixed_later_ready (e : (C) ≃ Fin (D+2)) (s : X.later.cores) :
    ∃ r : CoreScale, (X.later.core (T) s (Assemble.palette A v u e)).Ready theorem_2_4 r := by
  let i := X.later.left s
  let k := X.later.pair i
  let j := (X.later.data s).j
  let L := (X.later.data s).L
  let m := max ((P).part (.inr i)).card ((P).part (.inr k)).card
  let K := X.later.core (T) s (Assemble.palette A v u e)
  have size : (((P).part (.inr i)).card:ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _)
  have low := (X.fixed_size c concl (.inr i)).trans size
  obtain ⟨left,right⟩ := X.later.nonempty (T) s
  rcases concl.2.2.1 s (D+2) (Assemble.palette A v u e) with ⟨test,walks⟩ |
    ⟨skip,ll,lh,jh,odd,walks⟩
  · have target : X.targetPart c (.inr i) := (X.later_target c i).mpr test
    refine ⟨_,Assemble.application G (P) (.inr i) (Slots.palette A v u) e (listBase ch.mult ch.tp)
      mu left right (base_room ch large width low) (X.target_bounds c all wp _ target)
      (X.target_bounds c all wp _ (X.target_opposite c _ target)) ?_⟩
    exact walks
  · have eq : k.val.1 = s := X.later.pair_core i
    have other : ¬(T).test k.val.1 := by rwa [eq]
    have jl : 3 ≤ j := ll.trans lh
    have room := type_room ch large (tiny j jl) jl jh ll lh odd low
    have b := X.type_bounds c all k other
    rw [eq] at b
    refine ⟨_,Assemble.application G (P) (.inr i) (Slots.palette A v u) e
      (listScale ch.mult j L jl odd ll) mu left right room (X.type_bounds c all i skip) b ?_⟩
    intro _ x y h
    change 1/(j:ℝ)*(K.shape.size:ℝ)^(L-1) ≤ (K.graph.namedWalkCount L x y:ℝ)
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact walks x y h

set_option maxHeartbeats 2200000 in
theorem fixed_assembly (pal : r+p = D+2) :
    ∃ B : CoreAssembly G (D+2), B.Ready theorem_2_4 := by
  let e : (C) ≃ Fin (D+2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal])
  exact X.assemble c A v u e all.proper all.free
    (X.fixed_first_ready c concl ch large width mu all wp e)
    (X.fixed_later_ready c concl ch large width mu all wp tiny e)

theorem fixed_assemble (pal : r+p = D+2) : G.chi ≤ D+2 := by
  obtain ⟨B,h⟩ := X.fixed_assembly c concl ch large width mu all wp tiny pal
  exact B.chi_le theorem_2_4 (by omega) h

end
end MultiTotal.Graph.Extraction
