import MultiFixedColor.Bounds
import MultiType.GeometryGaps
import MultiType.Regions

/-! The two shores of an untested core have nearly the same order.
If one exceeds the test threshold, both are large enough for the
degree argument on missing pairs. For smaller orders the failure
of the test gives the missing pairs directly. -/

namespace MultiTotal

open Finset TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E]

structure FixedColor.AreaGeometry (G : Graph V E) [DecidableRel G.underlying.Adj]
    (P : Parts I V) (i : I) (D N : ℕ) (z ρ t : ℝ) : Prop where
  left : 7*t*D ≤ ((P.part i).card:ℝ) ∧ ((P.part i).card:ℝ) ≤ ((N:ℝ)+2)*D
  right : 7*t*D ≤ ((P.part (P.opposite i)).card:ℝ) ∧
    ((P.part (P.opposite i)).card:ℝ) ≤ ((N:ℝ)+2)*D
  diff : |((P.part i).card:ℝ) - (P.part (P.opposite i)).card| ≤ t/100*D
  sparse : ∀ U ⊆ P.part i, U.card ≤ D →
    ∑ x ∈ U, degreeTo G.underlying U x ≤ (1-50*z^2)*D*U.card
  ordinary : P.opposite i = i → (P.part i).card < D+2 →
    2*ρ*D^2 < ((G.gaps (P.part i) (P.part i)).card:ℝ)
  paired : P.opposite i ≠ i →
    ρ/3*D^2 < ((G.gaps (P.part i) (P.part (P.opposite i))).card:ℝ)

variable [Fintype V] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a t ε : ℝ}

theorem FixedColor.area_gaps {A B : Finset V} {ρ : ℝ} (bound : G.delta ≤ D)
    (pos : 0 < D) (large : 100 ≤ (D:ℝ)*ρ) (ts : t ≤ 1/40)
    (diff : |(A.card:ℝ)-B.card| ≤ t/100*D)
    (skip : ((max A.card B.card : ℕ):ℝ) ≤ (1+ρ)*D →
      (if A = B then 2*ρ else ρ)*D^2 < ((G.gaps A B).card:ℝ)) :
    (A = B → A.card < D+2 → 2*ρ*D^2 < ((G.gaps A A).card:ℝ)) ∧
    (Disjoint A B → ρ/3*D^2 < ((G.gaps A B).card:ℝ)) := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr pos
  by_cases size : ((max A.card B.card : ℕ):ℝ) ≤ (1+ρ)*D
  · have cost := skip size
    constructor
    · rintro rfl _
      rwa [ite_eq_left rfl] at cost
    · intro _
      split at cost <;> linarith only [cost,mul_le_mul_of_nonneg_right large dp.le,dp]
  rw [Nat.cast_max,not_le,lt_max_iff] at size
  obtain ⟨lo,hi⟩ := abs_le.mp diff
  have high := mul_le_mul_of_nonneg_right ts dp.le
  refine Typed.rejected bound pos large ?_ ?_ skip
  all_goals rcases size with h | h <;> linarith only [h,lo,hi,high,dp,large]

namespace Graph.Extraction

open Selection

variable (X : G.Extraction D n N J α z a β γ) (c : Cutoffs N n)
    (concl : X.FixedConclusions c t ε)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

include concl

theorem fixed_typed_degree (reg : ∀ x, G.deg x = D)
    (i : X.later.idx) (skip : ¬ (T).test i.val.1) (x : V) (hx : x ∈ (P).part (.inr i)) :
    ((G.star (G.keptEdges (P)) x).card:ℝ) ≤ α (X.later.data i.val.1).j*D := by
  rw [G.kept_missing (P) reg hx,
    (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) i]
  obtain ⟨_,_,_,_,_,_,_,_,retained⟩ := concl.2.1 i
  linarith only [retained skip x hx]

set_option maxHeartbeats 1300000 in
theorem fixed_typed_geometry (s : X.later.cores) (skip : ¬(T).test s)
    (large : 100 ≤ (D:ℝ)*c.ρ) (tp : 0 < t) (ts : t ≤ 1/40)
    (rate : 3*Selection.rate N n ≤ t/100) :
    FixedColor.AreaGeometry G (P) (.inr (X.later.left s)) D N z c.ρ t := by
  let j := X.later.left s
  let i : ↥X.A ⊕ X.later.idx := .inr j
  let A := (P).part i
  let B := (P).part ((P).opposite i)
  have dn := Nat.cast_nonneg (α := ℝ) D
  have size (k : X.later.idx) :
      7*t*D ≤ (((P).part (.inr k)).card:ℝ) ∧
      (((P).part (.inr k)).card:ℝ) ≤ ((N:ℝ)+2)*D :=
    ⟨le_trans (by linarith only [mul_nonneg tp.le dn]) (X.fixed_size c concl (.inr k)),
      (concl.2.1 k).2.1⟩
  have diff : |(A.card:ℝ)-B.card| ≤ t/100*D := by
    by_cases fixed : (P).opposite i = i
    · unfold B A
      rw [fixed,sub_self,abs_zero]
      positivity
    exact (X.fixed_diff c concl i fixed).trans (mul_le_mul_of_nonneg_right rate dn)
  have no : ((max A.card B.card : ℕ):ℝ) ≤ (1+c.ρ)*D →
      (if A = B then 2*c.ρ else c.ρ)*D^2 < ((G.gaps A B).card:ℝ) := by
    obtain ⟨l,r⟩ := X.later.original_vertices (T) s skip
    change A = _ at l
    change B = _ at r
    rw [l,r]
    intro upper
    exact lt_of_not_ge fun few => skip ⟨few,upper⟩
  have gaps := FixedColor.area_gaps X.bound X.positive large ts diff no
  refine ⟨size j,size (X.later.pair j),diff,?_,?_,?_⟩
  · intro U sub card
    exact X.first.exterior U card fun S hs =>
      ((X.later.host_away (T) S hs j).symm).mono_left sub
  · intro fixed
    exact gaps.1 (congrArg (P).part fixed.symm)
  · intro ne
    exact gaps.2 ((P).disjoint _ _ ne.symm)

end Graph.Extraction
end
end MultiTotal
