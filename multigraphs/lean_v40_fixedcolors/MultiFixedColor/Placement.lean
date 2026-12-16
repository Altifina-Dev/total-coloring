import MultiFixedColor.Setting
import MultiFixedColor.Table
import MultiFixedColor.OwnerRows

/-! The boundary coloring supplies the forbidden incidences
for every tested part. Apply the restrictions to these tables
and choose all vertex assignments simultaneously. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N J μ j r p k : ℕ} {α q : ℕ → ℝ} {β γ w a b η z θ₁ θ₂ κ δ ν t ε : ℝ}
    (X : G.Extraction d n N J α w a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

open Owners Slots

local notation "η₀" => 3*Selection.rate N n

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G d) → Fin r ⊕ Fin p}

variable (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = d)
    (sc : FixedColor.RowScale d p a w t c.lam c.ρ ν c.θ θ₂ (3*Selection.rate N n))
    (late : X.FixedColors c p r t θ₂ ν q A f)

include concl reg sc late

theorem fixed_slot_hits (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i) (l : C) :
    (A.coverage ((P).part i) l:ℝ) ≤ 101*w*d := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr X.positive : 0 < (d:ℝ))
  have bound := (X.fixed_owner_geometry c concl reg sc.density sc.scale i ht).2.1
  linarith only [X.fixed_slot_incidence c late i l,bound]

theorem fixed_slot_few (i : ↥X.A ⊕ X.later.idx) (_ht : X.targetPart c i)
    (other : (P).opposite i ≠ i ∨ X.smallPart c i) (l : C) :
    (A.coverage ((P).part i) l:ℝ) ≤ 2*w*d := by
  have bound : density G (P) d i ≤ w := by
    rcases other with pair|sm
    · exact X.coverage_density (T) sc.thin i (.inr pair)
    · exact FixedTrade.coverage_small X.positive (X.fixed_small_bounds c concl.2.1 sc.thin reg) i sm
  linarith only [late.general i l,mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α := ℝ) d)]

set_option maxHeartbeats 2700000 in
theorem fixed_table (i : ↥X.A ⊕ X.later.idx) (hi : X.targetPart c i)
    (b : Row G.underlying ((P).part i) (X.fixedExcluded c t A f i) d charge) :
    Restricted (allowed b.classes (forbidden G A f) b.slots) (t*d) charge (w/t^2) (c.lam/t) := by
  obtain ⟨degree,mass,cases⟩ := X.fixed_owner_geometry c concl reg sc.density sc.scale i hi
  have enough : 7*t*d ≤ (Fintype.card (Fin b.n):ℝ) := by
    rw [Fintype.card_fin]
    rcases b.count with h | h <;> rw [h]
    · rw [Nat.cast_min]
      refine le_min (X.fixed_slot_size c concl i hi).1 ?_
      push_cast
      have dn := Nat.cast_nonneg (α := ℝ) d
      linarith only [dn,mul_le_mul_of_nonneg_right sc.limits.tl dn]
    · exact (X.fixed_slot_size c concl i hi).1
  refine FixedColor.restrict G A f _ _ _ sc.limits sc.vn sc.light sc.close sc.spread X.positive
    sc.large enough b.inside b.small b.apart b.cap (X.all_exterior c sc.density) degree mass ?_
  rcases cases with ⟨near,tight⟩ | ⟨_,_,sm⟩
  · refine .inl ⟨?_,X.fixed_slot_hits c concl reg sc late i hi,late.exclusions.tight i hi tight⟩
    rw [Fintype.card_fin]
    exact (b.count.tight near (by linarith only [sc.spread,sc.limits.root]) c.width).1
  by_cases vis : Contacts.Visible G (P) t d i
  · exact .inr (.inr (fun y => X.fixed_excluded_good c i sm vis _ (b.avoid y)))
  exact .inr (.inl ⟨X.fixed_slot_few c concl reg sc late i hi (.inr sm),
    late.exclusions.hidden i sm vis⟩)

set_option maxHeartbeats 3700000 in
theorem fixed_placed_rows [Nonempty (Fin r ⊕ Fin p)]
    (b : ∀ i : {i // X.targetPart c i},
      Row G.underlying ((P).part i.val) (X.fixedExcluded c t A f i.val) d charge) :
    ∃ v : V → (C), (∀ i, (b i).assigned v) ∧
      (∀ i, X.targetPart c i → ∀ x ∈ (P).part i, v x ∉ forbidden G A f x) ∧
      ∀ i j, X.targetPart c i → X.targetPart c j →
        ∀ x ∈ (P).part i, ∀ y ∈ (P).part j, x ≠ y →
          ∀ e ∈ G.keptEdges (P), G.Inc x e → G.Inc y e → v x ≠ v y := by
  let Y := {i // X.targetPart c i}
  have dis : Pairwise fun i j : Y => Disjoint ((P).part i.val) ((P).part j.val) :=
    fun _ _ ne => (P).disjoint _ _ (fun h => ne (Subtype.ext h))
  have geo (i : Y) := X.fixed_owner_geometry c concl reg sc.density sc.scale i.val i.property
  have tables (i : Y) := X.fixed_table c concl reg sc late i.val i.property (b i)
  obtain ⟨v,placed,clear,proper⟩ :=
    FixedColor.rows (G.keptEdges (P)) b (forbidden G A f) sc.limits X.positive dis
      (fun i => (X.fixed_slot_size c concl i.val i.property).2)
      (fun i => (geo i).1) (fun i => (geo i).2.1) tables
  exact ⟨v,placed,fun i hi => clear ⟨i,hi⟩,
    fun i j hi hj x hx y hy => proper ⟨i,hi⟩ ⟨j,hj⟩ x y hx hy⟩

end
end MultiTotal.Graph.Extraction
