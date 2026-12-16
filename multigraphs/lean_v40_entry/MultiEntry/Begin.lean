import MultiEntry.Setup
import MultiEntry.Touch
import MultiEntry.Weaken

/-! A common frame for the two parity cases. For even degree the
two copies are disjoint, and the set of discarded names is empty.
For odd degree keep the test bounds on the joining vertices. -/

namespace MultiTotal.Graph.Setup

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

open Prepare TotalColoring.EvenHost
variable (R : Setup B S p) {N : ℕ}


variable [DecidableRel G.underlying.Adj] {n m j : ℕ}
    {α : ℕ → ℝ} {β γ r a b η z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

open Entry Layers

structure Parity (Z : Finset (Finset (B.Point U))) (N : ℕ) (D : Finset ↥A)
    (W : Finset (B.Point U)) (k : ℕ) : Prop where
  touch : Touch (S.graph B) D W d k
  even : Even k
  regular : W ⊆ R.regularSet
  pad : ∀ T ∈ R.neighborhoods ∪ Z, ((W ∩ T).card:ℝ) ≤ 2002*N*scale d
  few : ∀ T ∈ R.neighborhoods ∪ Z, T.card ≤ d → ((W ∩ T).card:ℝ) ≤ 2*scale d

theorem begin_graph (layout : R.frame.Layout Y L η θ) (tp : 0 < θ) (small : 8*θ ≤ 1)
    (mp : 0 < μ) (dp : 2 ≤ d) (en : 0 ≤ η) (j : ℕ) {Z : Finset (Finset (B.Point U))}
    (h : R.Prepared Z N) (bn : 0 ≤ b)
    (budget : allowance μ d η (numberBound μ d (2*η*d^2) θ) ≤ b) :
    ∃ D W k, R.Parity Z N D W k ∧ ∃ idx : B.Point U → Option (Fin p),
      let T := enlarge R.frame (Entry.pair (B.Point U)) idx
      let F' := Layers.active Bool (univ \ D) W
      T.Layout Y L η θ ∧ T.Legal F' ∧ T.Track F' k j b (5/((d-1:ℕ):ℝ)) := by
  by_cases de : Even d
  · have par : R.Parity Z N ∅ ∅ d := by
      refine ⟨touch_even _ Y.positive (R.degree_le small),de,empty_subset _,?_,?_⟩
      · intro T _
        simp only [empty_inter,card_empty,Nat.cast_zero]
        unfold scale
        positivity
      · intro T _ _
        simp only [empty_inter,card_empty,Nat.cast_zero]
        unfold scale
        positivity
    let idx : B.Point U → Option (Fin p) := fun _ => none
    let T := enlarge R.frame (Entry.pair (B.Point U)) idx
    have old := enlarge_layout R.frame (Entry.pair (B.Point U)) layout mp idx
    have eq : Layers.active Bool (univ \ (∅ : Finset ↥A)) (∅ : Finset (B.Point U)) = T.A := by
      ext e
      rcases e with ⟨k,e⟩ | x
      · simp only [Layers.inl_mem_active,mem_sdiff,mem_univ,notMem_empty,not_false_eq_true,
          and_self]
        exact iff_of_true trivial ((Layers.inl_mem_copies _ _ _ _).mpr (mem_univ _))
      · exact iff_of_false (fun he => notMem_empty x ((Layers.inr_mem_active _ _ _ _).mp he))
          (Layers.inr_notMem_copies _ R.frame.A x)
    refine ⟨∅,∅,d,par,idx,old,?_,?_⟩
    · rw [eq]
      exact old.legal
    · rw [eq]
      exact ((Entry.even_start T old j).2.weaken bn (by positivity))
  · obtain ⟨M,X,D,F',W,repair,idx,old,legal,tr⟩ := R.entry layout tp small mp dp en j h
    have ke : Even (d-1) := by
      rw [Nat.even_iff] at de ⊢
      omega
    exact ⟨M ∪ D ∪ F',W,d-1,⟨touch_odd repair dp (R.degree_le small),ke,
      repair.second.sub.trans sdiff_subset,repair.second.pad,repair.second.few⟩,
      idx,old,legal,tr.weaken budget le_rfl⟩

end
end MultiTotal.Graph.Setup
