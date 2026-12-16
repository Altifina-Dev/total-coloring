import MultiSlot.Rows
import MultiSlot.Setting

/-! Apply the common restriction of Lemma 12.1 at every target part,
then the simultaneous placement for all boundary conflicts. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Owners Slots Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "η" => 3*Selection.rate N n
local notation "C" => Fin r ⊕ Fin p

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)

include concl reg sc late

set_option maxHeartbeats 3700000 in
theorem placed_rows [Nonempty (Fin r ⊕ Fin p)]
    (b : ∀ i : {i // X.targetPart c i},
      Row G.underlying ((P).part i.val) (X.excludeSlots c A f i.val) D charge) :
    ∃ v : V → (C), (∀ i, (b i).assigned v) ∧
      (∀ i, X.targetPart c i → ∀ x ∈ (P).part i, v x ∉ forbidden G A f x) ∧
      ∀ i j, X.targetPart c i → X.targetPart c j →
        ∀ x ∈ (P).part i, ∀ y ∈ (P).part j, x ≠ y →
          ∀ e ∈ G.keptEdges (P), G.Inc x e → G.Inc y e → v x ≠ v y := by
  let Y := {i // X.targetPart c i}
  have dis : Pairwise fun i j : Y => Disjoint ((P).part i.val) ((P).part j.val) :=
    fun _ _ ne => (P).disjoint _ _ (fun h => ne (Subtype.ext h))
  have geo (i : Y) := X.owner_geometry c concl reg sc.density sc.spread i.val i.property
  have tables (i : Y) :
      Restricted (allowed (b i).classes (forbidden G A f) (b i).slots) D charge z c.lam := by
    refine X.lemma_12_1 c concl reg sc.limits sc.thin sc.large A f late.exclusions i.val
      i.property (X.slot_incidence c sc late i.val) _ _ ?_ (b i).inside (b i).small
      (b i).apart ?_ ?_
    · rw [Fintype.card_fin]
      exact (b i).count
    · intro l
      exact_mod_cast (b i).cap l
    · intro sm vis y
      exact X.excluded_good c i.val sm vis _ ((b i).avoid y)
  obtain ⟨v,placed,clear,proper⟩ :=
    Owners.rows (G.keptEdges (P)) b (forbidden G A f) sc.limits X.positive dis
      (fun i => (X.slot_size c concl reg sc i.val i.property).2)
      (fun i => (geo i).1) (fun i => (geo i).2.1) tables
  exact ⟨v,placed,fun i hi => clear ⟨i,hi⟩,
    fun i j hi hj x hx y hy => proper ⟨i,hi⟩ ⟨j,hj⟩ x y hx hy⟩

end
end MultiTotal.Graph.Extraction
