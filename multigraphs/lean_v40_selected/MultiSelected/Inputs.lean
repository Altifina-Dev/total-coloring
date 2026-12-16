import MultiSelected.Groups
import MultiSelected.Open

/-! Pad the two test families to a common index set with empty
tests. Whole paired cores have width at least 0.49 times the degree.
The original parts need only be disjoint and of bounded size. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N : ℕ} {u z γ η t l T τ : ℝ} {X : System C S m T τ} {D : V → ℝ}
    (spec : PathEstimates G U R F A B S u z γ d X)
    (p : ReserveData G R D A B S d N γ η u t l) (small : 4*η ≤ 0.49*z)

variable {J : Type} [Fintype J] (part : J → Finset V)

def partSites (I : Type) (part : J → Finset V) : J ⊕ I → Finset V :=
  Sum.elim part (fun _ => ∅)

def coreSites (J : Type) (A B : I → Finset V) : J ⊕ I → Finset V :=
  Sum.elim (fun _ => ∅) fun i => A i ∪ B i

def coreSize (J : Type) (A B : I → Finset V) (d : ℕ) : J ⊕ I → ℝ :=
  Sum.elim (fun _ => d) fun i => width (A i) (B i)

omit [Fintype V] in
theorem part_once (few : Pairwise fun i j => Disjoint (part i) (part j)) (v : V) :
    (univ.filter fun i => v ∈ partSites I part i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  cases i with
  | inr i => exact False.elim (notMem_empty _ a)
  | inl i =>
    cases j with
    | inr j => exact False.elim (notMem_empty _ b)
    | inl j =>
      by_contra ne
      exact disjoint_left.mp (few (i := i) (j := j) (fun eq => ne (by rw [eq]))) a b

omit [Fintype V] in
theorem Zones.core_once (a : Walk.Zones A B S) (J : Type) [Fintype J] (v : V) :
    (univ.filter fun i => v ∈ coreSites J A B i).card ≤ 2 := by
  refine le_trans (card_le_one.mpr ?_) (by decide)
  intro i hi j hj
  have f := (mem_filter.mp hi).2
  have g := (mem_filter.mp hj).2
  cases i with
  | inl i => exact False.elim (notMem_empty _ f)
  | inr i =>
    cases j with
    | inl j => exact False.elim (notMem_empty _ g)
    | inr j =>
      by_contra ne
      exact disjoint_left.mp (a.dis i j (fun eq => ne (by rw [eq]))) f g

omit [Fintype V] [Fintype I] in
include p in
theorem ReserveData.core_size (np : 1 ≤ N) (i : I) :
    ((A i ∪ B i).card : ℝ) ≤ 4002*(N:ℝ)*d := by
  rw [card_union_of_disjoint (p.zones.ab i),Nat.cast_add]
  have np' : (1:ℝ) ≤ N := by exact_mod_cast np
  linarith only [(p.pairs i).left.size,(p.pairs i).right.size,
    mul_le_mul_of_nonneg_right np' (Nat.cast_nonneg (α := ℝ) d), p.scale.dp]

include spec p in
theorem PathEstimates.support : X.RowSupport ((1+⌈(N:ℝ)+2⌉₊)*d) := by
  rw [show (N:ℝ)+2 = ((N+2:ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast,
    show 1+(N+2) = N+3 by omega]
  exact spec.row_support p

end
end MultiTotal.Walk
