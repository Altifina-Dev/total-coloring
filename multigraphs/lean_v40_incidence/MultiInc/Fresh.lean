import MultiInc.Combined
import MultiInc.Cost
import MultiInc.Typed
import MultiInc.TypedParts
import MultiDivision.Cases

/-! The four conclusions of Theorem 5.6 on one coloring. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect Bits TotalColoring.Extraction Stage
open TotalColoring.Reserve Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

variable (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

structure LateColors (p r : ℕ) (ν : ℝ) (q : ℕ → ℝ)
    (A : (G.spanning (G.keptEdges (P))).Painting (Fin r ⊕ Fin p))
    (f : ↥((Z).exterior G D) → Fin r ⊕ Fin p) : Prop where
  free : ∀ x, ¬A.hit (f x) x.val
  proper : ∀ x y, (constraint G.underlying D (weightThreshold σ)
    ((Z).exterior G D) ((Z).targets G D X.A)).Adj x.val y.val → f x ≠ f y
  exclusions : X.Exclusions c ν f
  general : ∀ i l, (A.coverage ((P).part i) l:ℝ) ≤
    density G (P) D i*D + Real.sqrt (σ^2)*D
  typed : ∀ i : X.later.idx, ¬ (T).test i.val.1 → ∀ l,
    (A.coverage ((P).part (.inr i)) l:ℝ) ≤ q (X.later.data i.val.1).j*D
  ordinary : ∀ i, (P).opposite i = i → (P).part i ∈ (Z).targets G D X.A →
    let U := Ordinary.columns ((P).part i).card (A.coverage ((P).part i))
    U.card ≤ 2*((P).part i).card ∧
    (X.smallPart c i → Visible G (P) D i → c.θ/100000*p/2 ≤ (U.card:ℝ))
  paired : ∀ i, (P).opposite i ≠ i →
    let s := A.offset ((P).part i) ((P).part ((P).opposite i)) (difference (P) i)
    Trade.bounds s D (Walk.width ((P).part i) ((P).part ((P).opposite i))) (10^8) ∧
    (X.smallPart c i → Visible G (P) D i → c.θ/100000*p/2 ≤ Trade.mass s)

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t ε L κ ν δ : ℝ} {q : ℕ → ℝ}

set_option maxHeartbeats 6500000 in
theorem ColoredHost.late {k w : ℕ}
    (input : X.ColoredHost c p j r h m t (3*Selection.rate N n) ε L κ ν δ)
    (concl : X.Conclusions c (weightThreshold σ)) (reg : ∀ x, G.deg x = D) (mu : G.mu ≤ 2)
    (thin : 3*Selection.rate N n ≤ 100*σ) (pal : r+p=D+2) (half : D ≤ 2*r)
    (large : Stage.Large p D N m j c.θ (3*Selection.rate N n) t β)
    (tiny : 6*(3*Selection.rate N n) ≤ c.θ/100000*(4*share j))
    (short : 400*c.θ < 4*share j) (cost : κ + 4*δ ≤ (4*share j)/10000)
    (params : TotalColoring.Kempe.Scale p D k w (σ^2) ν (weightThreshold σ))
    (pay : IncidenceCosts D N J q α (4*share j) (3*Selection.rate N n) σ)
    (np : 3 ≤ N) (four : 4 ≤ D) :
    ∃ A f, X.LateColors c p r ν q A f := by
  obtain ⟨B,_,_,_,_,_,late⟩ := input
  obtain ⟨contacts,out⟩ := X.exterior_contacts c thin
  have geo := X.small_bounds c concl reg
  have nonempty := X.parts_nonempty c concl
  have joint := late.together X.positive contacts out (X.target_two c concl) params
    nonempty geo large pal short cost tiny
  obtain ⟨Y,paint,M,A',A,f,joined,counts,after,parity,free⟩ :=
    joint.adjusted X.positive mu (X.parts_exterior c) nonempty geo
      (X.few_absorbed c reg np) large pal short cost tiny pay.error
  have gp : 0 < 4*share j := by unfold share; positivity
  have en : 0 ≤ 3*Selection.rate N n := by unfold Selection.rate; positivity
  refine ⟨A,f,free,joined.labels.proper,X.exclusions c concl thin f joined.labels,
    counts.general after.penalty gp en pay.general,?_,?_,after.paired⟩
  · apply X.typed_incidence c reg counts after.penalty gp half
    intro i hi hj
    rw [mul_assoc 2]
    exact pay.typed i hi hj
  · intro i fixed target
    have bounds := parity i fixed
    refine ⟨bounds.1 ?_,bounds.2⟩
    by_cases sm : X.smallPart c i
    · exact Or.inl sm
    right
    rw [pal]
    exact (X.ordinary_other c concl four fixed target (fun pick => sm pick.1)).1

end
end MultiTotal.Graph.Extraction
