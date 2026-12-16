import MultiPrepare.Sampled
import MultiGrouped.Built

/-! A degree threshold independent of the order, and the degree
bounds used to count the preliminary tests. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

def CanSample (N μ d : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (G : Graph V E) (R X : Finset V) (M : Finset E) (T : Finset (Finset V)),
      X ⊆ R → (∀ x ∈ X, G.star M x = ∅) →
      (∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ) →
      (∀ x, ((X ∩ nbr G R x).card:ℝ) ≤ 18*error d) →
      (∀ x, nbr G R x ∈ T) →
      (∀ S ∈ T, (S.card:ℝ) ≤ 2001*N*d) →
      (∀ x, (T.filter fun S => x ∈ S).card ≤ 4*d) →
      ∃ B Z, Second G R M X T N d B Z

theorem can_sample (N μ : ℕ) (np : 1 ≤ N) (mp : 1 ≤ μ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, CanSample N μ d := second N μ np mp

end
end MultiTotal.Prepare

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

variable (R : Setup B S p)

def regularSet := R.plan.X ∪ R.plan.W

theorem regular_iff (x : B.Point U) : x ∈ R.regularSet ↔ B.ix x = none := R.reg x

theorem regular_deg (x : B.Point U) (hx : x ∈ R.regularSet) :
    (S.graph B).deg x = d := R.regular x hx

include R in
theorem degree_le (small : 8*θ ≤ 1) (x : B.Point U) :
    (S.graph B).deg x ≤ d := by
  rcases x with x | ⟨i,t⟩
  · exact (R.regular_deg _ ((R.reg _).mpr rfl)).le
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (S.rep_bound B i t).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg d) small)

theorem bundle_le [Fintype F] (hm : H.mu ≤ μ)
    (x : B.Point U) (hx : x ∈ R.regularSet) (y : B.Point U) (hy : y ∈ R.regularSet) :
    ((S.graph B).bundle x y).card ≤ μ := by
  have xi := (R.reg x).mp hx
  have yi := (R.reg y).mp hy
  rcases x with x | z
  · rcases y with y | w
    · exact S.mult B hm x y
    · contradiction
  · contradiction

end
end MultiTotal.Graph.Setup
