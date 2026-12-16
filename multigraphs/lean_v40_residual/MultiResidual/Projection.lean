import MultiFinal.ReserveTrace
import MultiPhysical.Start
import MultiEntry.ReserveResult

/-! Regular vertices of the expanded graph project injectively,
even after restricting to the untouched vertices. The retained
reserve names give an injection in the same direction. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J]

variable {Q : G.PadGraphs C.pads N d} {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "H" => Support.graph (C.support G Q reg) B

local notation "G₀" => expanded C G Q
local notation "T" => vertices C G N d
local notation "K" => ground C G Q


def regularSet (C : Grouping P J) (G : Graph V E) (N d : ℕ) :=
  univ.filter (fun v : ↥(vertices C G N d) => ¬ C.inside v.val)

omit [Fintype J] in
theorem mem_regular (x : ↥T) :
    x ∈ regularSet C G N d ↔ ¬ C.inside x.val := by
  simp only [regularSet,mem_filter,mem_univ,true_and]

variable {W : Finset ↥(vertices C G N d)} {A : Finset (expanded C G Q).EdgeType}

def sourceName (sub : A ⊆ reserved C G Q O)
    (e : ↥A) : ↥K := ((selected (activeGraph C G Q) (T) _ _).mp (sub e.property)).choose

omit [DecidableEq V] [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType] in
theorem sourceName_spec (sub : A ⊆ reserved C G Q O) (e : ↥A) :
    (sourceName sub e).val ∈ O ∧ e.val = Sum.inl (sourceName sub e) :=
  ((selected (activeGraph C G Q) (T) _ _).mp (sub e.property)).choose_spec

def trace (reg₀ : W ⊆ regularSet C G N d) (sub : A ⊆ reserved C G Q O) :
    FinalStep.ReserveTrace (G₀) W A (H) (R.plan.X ∪ R.plan.W) O where
  vertex := {
    toFun x := B.project x.val.val
    inj' := by
      intro x y eq
      exact Subtype.ext (Subtype.ext (B.isolated ((mem_regular _).mp (reg₀ y.property)) _ eq)) }
  edge := {
    toFun e := (sourceName sub e).val
    inj' := by
      intro e f eq
      apply Subtype.ext
      rw [(sourceName_spec sub e).2,(sourceName_spec sub f).2]
      exact congrArg Sum.inl (Subtype.ext eq) }
  regular := by
    intro x
    have ok : B.ix (B.project x.val.val) = none := by
      rw [B.outside ((mem_regular _).mp (reg₀ x.property))]
      rfl
    change B.project x.val.val ∈ R.plan.X ∪ R.plan.W
    simpa only [Setup.regularSet,mem_union] using (R.regular_iff _).mpr ok
  reserved := fun e => (sourceName_spec sub e).1
  incidence := by
    intro e x inc
    rw [(sourceName_spec sub e).2] at inc
    exact inc.imp (fun a => congrArg B.project (congrArg Subtype.val a))
      (fun a => congrArg B.project (congrArg Subtype.val a))

set_option maxHeartbeats 1300000 in
theorem gap [DecidableEq E] (h : Entry.Reserved R.frame O k N j z)
    (reg₀ : W ⊆ regularSet C G N d) (sub : A ⊆ reserved C G Q O)
    (small : W.card ≤ R.frame.n) :
    2*(((G₀).inside W ∩ A).card:ℝ) ≤ (1-R.frame.g)*k*W.card := by
  obtain ⟨Y,good,eq,le⟩ := (trace R reg₀ sub).inside W (Subset.refl _)
  have bound := h.gap Y good (eq.le.trans small)
  rw [eq] at bound
  have low := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans (le_of_eq ?_) (low.trans (le_trans (le_of_eq ?_) bound))
  all_goals
    refine congrArg (fun t : ℕ => 2 * (t:ℝ)) ?_
    apply congrArg Finset.card
    ext e
    simp only [mem_inter]

end
end MultiTotal.Residual
