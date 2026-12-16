import MultiInputs.Goal
import MultiInputs.Matched
import MultiEntry.Outcome

/-! The same initial split works for all later test families.
The preliminary parity correction controls the joining vertices
both on the neighborhoods and on every padding shore. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare Division Division.Frame Iteration
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

open TotalColoring.EvenHost
variable (R : Setup B S p) {N : ℕ}


variable [DecidableRel G.underlying.Adj] {n m j : ℕ}
    {α : ℕ → ℝ} {β γ r a b η z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

open Entry Layers

variable [Fintype F] {K O : Type} [Fintype O] {u e : ℕ}
    {Z : Finset (Finset (B.Point U))}

private abbrev pointEq (B : Packing C G μ d θ) (U : Type) : DecidableEq (B.Point U) :=
  inferInstance

set_option maxHeartbeats 1800000 in
theorem run [inst : DecidableEq (B.Point U)] (t : ℕ)
    (Y₁ Y₂ : K → Finset (B.Point U)) (q : O → K) (w : O → ℝ)
    (start : R.Started Z N j (3*b) η z ((d:ℝ)^(-(1:ℝ)/8)/z) Y L)
    (sc : Scale p u μ N j d R.frame.g b η θ z β)
    (reg : ∀ x, G.deg x = d) (mult : H.mu ≤ μ) (cap : 8*θ ≤ 1)
    (target : (t:ℝ) ≤ (1-20*z)*d+2) (small : ∀ i, w i ≤ η)
    (both : ∀ i, ∃ T ∈ Z, Y₁ i ⊆ T ∧ Y₂ i ⊆ T)
    (data : ∀ X : Finset (Finset (B.Point U)),
      (∀ T ∈ X, T ⊆ R.regularSet ∧ T.card ≤ d) →
      (∀ x, (X.filter fun T => x ∈ T).card ≤ d^e) →
      ∃ H, X ⊆ H ∧ R.neighborhoods ⊆ H ∧
        Regular R.plan Y₁ Y₂ H d N (e+6) ∧
        ∃ l, Setting R.frame Y L (fun i => Y₁ (q i)) (fun i => Y₂ (q i)) w H
          j u l (3*b) η θ z) :
    Outcome R.frame (fun i => Y₁ (q i)) (fun i => Y₂ (q i)) Y₁ Y₂
      R.neighborhoods R.regularSet t N j e z η b := by
  have eq : inst = pointEq B U := Subsingleton.elim _ _
  subst inst
  obtain ⟨D,W,d',par,idx,k,M,lay,_,_,split,reserved⟩ := start
  refine ⟨k,edgeSlice M false,reserved false,?_⟩
  intro X xs xf
  obtain ⟨H',xh,nh,tests,l,setting⟩ := data X xs xf
  have bound (T : Finset (B.Point U)) (ht : ∃ T' ∈ Z, T ⊆ T') :
      ((W ∩ T).card:ℝ) ≤ 2002*N*(d:ℝ)^((7:ℝ)/8) := by
    obtain ⟨T',hit,sub⟩ := ht
    exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) sub))).trans
      (par.pad _ (mem_union_right _ hit))
  have lo (i : K) := bound (Y₁ i) (by obtain ⟨S,h,m,_⟩ := both i; exact ⟨S,h,m⟩)
  have hi (i : K) := bound (Y₂ i) (by obtain ⟨S,h,_,m⟩ := both i; exact ⟨S,h,m⟩)
  obtain ⟨M',D',F',fam,num⟩ :=
    matched (D := D) (W := W) (R := M) (idx := idx) t setting rfl (fun _ _ => rfl)
      (R.bundle_le mult) sc par.touch.near par.touch.le lay split target small par.regular
      (fun i => lo (q i)) (fun i => hi (q i)) false
  refine ⟨M',D',F',estimates fam num tests xh nh ?_ lo hi⟩
  intro T ht
  have sz := (R.tests_small reg cap T ht).2
  exact ⟨sz,par.few _ (mem_union_left _ ht) sz⟩

end
end MultiTotal.Inputs
