import MultiFixedColor.Typed
import MultiFixedColor.Exclude
import MultiFixedTrade.Host

/-! A single painting for both the simultaneous placement on the
target parts and the later assignments in order of type. -/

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

open FixedTrade

def groupedFlag {I L : Type} {R : Parts I V} (B : Grouping R L) (i : I) : Bool :=
  decide (i ∉ B.K)

omit [Fintype V] in
theorem groupedFlag_iff {I L : Type} {R : Parts I V} (B : Grouping R L) (i : I) :
    groupedFlag B i = true ↔ i ∉ B.K := by simp [groupedFlag]

structure FixedColors (p r : ℕ) (t θ₂ ν : ℝ) (q : ℕ → ℝ)
    (A : (G.spanning (G.keptEdges (P))).Painting (Fin r ⊕ Fin p))
    (f : ↥((Z).exterior G d) → Fin r ⊕ Fin p) : Prop where
  free : ∀ x, ¬A.hit (f x) x.val
  proper : ∀ x y, G.underlying.Adj x.val y.val → f x ≠ f y
  exclusions : X.FixedExclusions c t ν f
  general : ∀ i l, (A.coverage ((P).part i) l:ℝ) ≤ density G (P) d i*d + w*d
  typed : ∀ i : X.later.idx, ¬ (T).test i.val.1 → ∀ l,
    (A.coverage ((P).part (.inr i)) l:ℝ) ≤ q (X.later.data i.val.1).j*d
  ordinary : ∀ i, (P).opposite i = i →
    let W := Ordinary.columns ((P).part i).card (A.coverage ((P).part i))
    W.card ≤ 2*((P).part i).card ∧
    (X.smallPart c i → Contacts.Visible G (P) t d i → θ₂*p/2 ≤ (W.card:ℝ))
  grouped : ∀ i, (P).opposite i = i → i ∉ (X.grouping (T)).K →
    ((Ordinary.columns ((P).part i).card (A.coverage ((P).part i))).card:ℝ) ≤
      1.5*((P).part i).card
  paired : ∀ i, (P).opposite i ≠ i →
    let s := A.offset ((P).part i) ((P).part ((P).opposite i)) (difference (P) i)
    Menu s (groupedFlag (X.grouping (T)) i) d
      (Walk.width ((P).part i) ((P).part ((P).opposite i))) ∧
      (X.smallPart c i → Contacts.Visible G (P) t d i → θ₂*p/2 ≤ Trade.mass s)

variable [DecidableEq V] [DecidableEq E]

set_option maxHeartbeats 4200000 in
theorem fixed_colors (B : X.Host (T) μ j (β/8) (3*b) θ₁ η (θ₁*(20*z)))
    (concl : X.FixedConclusions c (fixedScale μ) ε) (reg : ∀ x, G.deg x = d)
    (tp : 0 ≤ fixedScale μ) (pay : 2*b ≤ w)
    (scales : ∀ j, 3 ≤ j → j ≤ J → FixedColor.TypedScale N μ d θ₁ (20*z) (α j) (q j))
    (geo : FixedTrade.Geometry (X.grouping (T)) G (X.smallPart c) ((Z).exterior G d)
      ((Z).targets G d X.A) d p μ θ₁ η b w)
    (num : Numeric (⌈400/(θ₁*(20*z))⌉₊+8) μ N d r p k z θ₁ θ₂ (β/8) b η κ δ)
    (painted : Painted (B := B.packing) (Q := B.Q) (X.smallPart c)
      ((Z).exterior G d) ((Z).targets G d X.A) r p θ₁ θ₂ z b η κ δ ε w ν) :
    ∃ A f, X.FixedColors c p r (fixedScale μ) θ₂ ν q A f := by
  obtain ⟨O,U₀,Y,Y₂,paint,done,sub,Y',A,A',f,joined,cov,h⟩ := painted
  refine ⟨A',f,h.free,fun x y adj =>
    joined.labels.proper x y ⟨x.property,y.property,adj.ne,.inl adj⟩,
    X.fixed_exclusions_for c concl tp f _ joined.labels,?_,?_,h.ordinary,?_,h.paired⟩
  · intro i l
    exact (h.general i l).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right pay (by positivity)))
  · exact FixedColor.typed X c B.packing B.Q B.pads done joined cov h.trades
      scales reg num.localScale num.enough
  · intro i fixed hi
    rw [funext (h.trades.ordinary i fixed)]
    exact (Placement.parity_grouped_bound _ _ B.Q B.pads Y₂ sub joined.original done.parity
      num.fee i fixed hi (geo.late i hi)).le

end
end MultiTotal.Graph.Extraction
