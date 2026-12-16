import MultiType.GeometryGaps
import MultiTotalNext.PadSelected
import MultiTotalNext.SelectedWalks

/-! The two parts of an untested core have kept their original
vertices. Their orders, degree bounds and missing pairs therefore
apply directly at the two host indices used by the local coloring. -/

namespace MultiTotal

open Finset TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E]

structure Typed.Geometry (G : Graph V E) [DecidableRel G.underlying.Adj]
    (P : Parts I V) (i : I) (D n N : ℕ) (z ρ : ℝ) : Prop where
  left : 0.49*D ≤ ((P.part i).card:ℝ) ∧ ((P.part i).card:ℝ) ≤ ((N:ℝ)+2)*D
  right : 0.49*D ≤ ((P.part (P.opposite i)).card:ℝ) ∧
    ((P.part (P.opposite i)).card:ℝ) ≤ ((N:ℝ)+2)*D
  diff : |((P.part i).card:ℝ) - (P.part (P.opposite i)).card| ≤ 0.001*D
  sparse : ∀ U ⊆ P.part i, U.card ≤ D →
    ∑ x ∈ U, degreeTo G.underlying U x ≤ (1-50*z^2)*D*U.card
  across : ∀ x ∈ P.part i, (1-1/(n:ℝ))*D ≤ G.edgeTo (P.part (P.opposite i)) x
  degree : P.opposite i = i → ∀ x ∈ P.part i, (1-1/(n:ℝ))*D ≤ G.edgeTo (P.part i) x
  ordinary : P.opposite i = i → (P.part i).card < D+2 →
    2*ρ*D^2 < ((G.gaps (P.part i) (P.part i)).card:ℝ)
  paired : P.opposite i ≠ i →
    ρ/3*D^2 < ((G.gaps (P.part i) (P.part (P.opposite i))).card:ℝ)

namespace Graph

variable [Fintype V] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a : ℝ}

open Selection

private theorem raw_order {Y : Finset V} (P : G.Selection D n N J α β γ Y)
    (c : Cutoffs N n) (mu : G.mu ≤ 2) (i : P.idx) :
    0.49*D ≤ ((P.part i).card:ℝ) ∧ ((P.part i).card:ℝ) ≤ ((N:ℝ)+2)*D := by
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp ((P.data (P.pair i).val.1).positive (P.pair i).val.2)
    have h := P.initial_degree (P.pair i) x hx
    rw [P.invol] at h
    have le := h.trans (G.edgeTo_le_multiple mu _ _)
    rw [Nat.cast_ofNat] at le
    have dn := Nat.cast_nonneg (α := ℝ) D
    linarith only [le,degreeTo_le_card G.underlying (P.part i) x,
      mul_le_mul_of_nonneg_right (initial_small c) dn,dn]
  · have le : ((P.part i).card:ℝ) ≤ (N:ℝ)*D := by
      exact_mod_cast (P.data i.val.1).size_bound i.val.2
    linarith only [le,Nat.cast_nonneg (α := ℝ) D]

namespace Extraction

variable (X : G.Extraction D n N J α z a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem typed_geometry (s : X.later.cores) (skip : ¬(T).test s) (mu : G.mu ≤ 2)
    (large : 100 ≤ (D:ℝ)*c.ρ) (thin : 3*rate N n ≤ 1/100000) :
    Typed.Geometry G (P) (.inr (X.later.left s)) D n N z c.ρ := by
  let j := X.later.left s
  let i : ↥X.A ⊕ X.later.idx := .inr j
  let A := (P).part i
  let B := (P).part ((P).opposite i)
  have oldA : A = X.later.part j := X.later.unchanged (T) j skip
  have oldB : B = X.later.part (X.later.pair j) :=
    X.later.unchanged (T) (X.later.pair j) (by rw [X.later.pair_core]; exact skip)
  have left : 0.49*D ≤ (A.card:ℝ) ∧ (A.card:ℝ) ≤ ((N:ℝ)+2)*D := by
    rw [oldA]
    exact raw_order X.later c mu _
  have right : 0.49*D ≤ (B.card:ℝ) ∧ (B.card:ℝ) ≤ ((N:ℝ)+2)*D := by
    rw [oldB]
    exact raw_order X.later c mu _
  have no : ((max A.card B.card : ℕ):ℝ) ≤ (1+c.ρ)*D →
      (if A = B then 2*c.ρ else c.ρ)*D^2 < ((G.gaps A B).card:ℝ) := by
    obtain ⟨l,r⟩ := X.later.original_vertices (T) s skip
    change A = _ at l
    change B = _ at r
    rw [l,r]
    intro size
    exact lt_of_not_ge fun few => skip ⟨few,size⟩
  have gaps := Typed.rejected X.bound X.positive large left.1 right.1 no
  have low : ∀ x ∈ A, (1-1/(n:ℝ))*D ≤ G.edgeTo B x := by
    rw [oldA,oldB]
    exact X.later.initial_degree j
  refine ⟨left,right,?_,?_,low,?_,?_,?_⟩
  · change |(A.card:ℝ)-B.card| ≤ _
    rw [oldA,oldB]
    have a1 := X.later.size_diff (T) X.bound X.positive j
    have a2 := X.later.size_diff (T) X.bound X.positive (X.later.pair j)
    rw [X.later.invol] at a2
    have dn := Nat.cast_nonneg (α := ℝ) D
    have lim := mul_le_mul_of_nonneg_right thin dn
    exact abs_le.mpr ⟨by linarith only [a1,dn,lim],by linarith only [a2,dn,lim]⟩
  · intro U sub size
    exact X.first.exterior U size fun S hs =>
      ((X.later.host_away (T) S hs j).symm).mono_left sub
  · intro fixed
    change (P).opposite i = i at fixed
    unfold B at low
    rwa [fixed] at low
  · intro fixed
    exact gaps.1 (congrArg (P).part fixed.symm)
  · intro ne
    exact gaps.2 ((P).disjoint _ _ ne.symm)

end Extraction
end Graph
end
end MultiTotal
