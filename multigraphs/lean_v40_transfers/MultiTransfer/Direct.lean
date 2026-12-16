import MultiPath.ExceptionalLaw

/-!
## Projecting the distribution of exceptional transfers onto their terminals

An exceptional start uses the uniform law on the actual available names
to its assigned paired core. The probability of a terminal is the sum
of the probabilities of the parallel names reaching it. All other
starting vertices have zero rows.
-/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def direct (G : Graph V E) (R F U : Finset E) (S : Finset V) (A B : I → Finset V)
    (e : V → Option I) (x y : V) : ℝ :=
  if x ∈ S ∧ ¬(G.star U x).Nonempty then
    match e x with
    | none => 0
    | some i => ∑ a, if singleEnd G x a = y then singleProb G R F U (A i ∪ B i) x a else 0
  else 0

def SingleLaw (G : Graph V E) (R F U : Finset E) (A B : I → Finset V)
    (e : V → Option I) (ε u : ℝ) : Prop :=
  ∀ x i, e x = some i →
    let f := singleProb G R F U (A i ∪ B i) x
    (∑ a, f a) = 1 ∧ (∀ a, 0 ≤ f a ∧ f a ≤ 2 / (ε * u)) ∧
    ∀ y, (∑ a, if singleEnd G x a = y then f a else 0) ≤ 4 / (ε * u)

theorem direct_nn (G : Graph V E) (R F U : Finset E) (S : Finset V) (A B : I → Finset V)
    (e : V → Option I) (x y : V) : 0 ≤ direct G R F U S A B e x y := by
  unfold direct
  split
  · split
    · exact le_rfl
    · refine sum_nonneg fun a _ => ?_
      unfold singleProb
      split_ifs <;> first | exact le_rfl | positivity
  · exact le_rfl

variable {G : Graph V E} {R F U : Finset E} {S : Finset V} {A B : I → Finset V}
    {e : V → Option I} {ε u b : ℝ} {x y : V} {i : I}

theorem direct_apply (R F : Finset E) (A B : I → Finset V) (hx : x ∈ S)
    (miss : ¬(G.star U x).Nonempty) (hi : e x = some i) (y : V) :
    direct G R F U S A B e x y =
      ∑ a, if singleEnd G x a = y then singleProb G R F U (A i ∪ B i) x a else 0 := by
  rw [direct, ite_eq_left ⟨hx, miss⟩, hi]

theorem direct_support (pos : 0 < direct G R F U S A B e x y) :
    x ∈ S ∧ ¬(G.star U x).Nonempty ∧
    ∃ i, e x = some i ∧ y ∈ A i ∪ B i ∧ ¬(G.star U y).Nonempty ∧
      ∃ a ∈ R, a ∉ F ∧ a ∈ G.bundle x y := by
  unfold direct at pos
  split at pos
  · rename_i hx
    cases hi : e x with
    | none => simp [hi] at pos
    | some i =>
      simp only [hi] at pos
      refine ⟨hx.1, hx.2, i, rfl, ?_⟩
      by_contra no
      apply not_le_of_gt pos
      refine sum_nonpos fun a _ => ?_
      split
      · rename_i endpt
        apply le_of_not_gt
        intro hit
        have ha := singleProb_pos.mp hit
        obtain ⟨hr, hf, _, core, free⟩ := mem_singleChoices.mp ha
        apply no
        rw [← endpt]
        exact ⟨core, free, a, hr, hf, single_bundle ha⟩
      · exact le_rfl
  · exact (lt_irrefl _ pos).elim

theorem direct_zero (off : ¬(x ∈ S ∧ ¬(G.star U x).Nonempty ∧ ∃ i, e x = some i)) :
    direct G R F U S A B e x y = 0 := by
  refine le_antisymm (le_of_not_gt fun pos => ?_) (direct_nn ..)
  obtain ⟨hx, miss, i, hi, _⟩ := direct_support pos
  exact off ⟨hx, miss, i, hi⟩

namespace SingleLaw

variable (law : SingleLaw G R F U A B e ε u)
include law

theorem row (hx : x ∈ S) (miss : ¬(G.star U x).Nonempty) (hi : e x = some i) :
    (∑ y, direct G R F U S A B e x y) = 1 := by
  simp_rw [direct_apply R F A B hx miss hi]
  rw [sum_comm]
  simpa only [sum_ite_eq, mem_univ, ite_true] using (law x i hi).1

theorem cap (ep : 0 < ε) (up : 0 < u) (S : Finset V) (x y : V) :
    direct G R F U S A B e x y ≤ 4 / (ε * u) := by
  by_cases pos : 0 < direct G R F U S A B e x y
  · obtain ⟨hx, miss, i, hi, _⟩ := direct_support pos
    rw [direct_apply R F A B hx miss hi]
    exact (law x i hi).2.2 y
  · exact (le_of_not_gt pos).trans (by positivity)

theorem column (zones : Zones A B S) (ep : 0 < ε) (up : 0 < u) (bn : 0 ≤ b)
    (few : ∀ i, ((S.filter fun x => ¬(G.star U x).Nonempty ∧ e x = some i).card : ℝ) ≤ b)
    (y : V) : (∑ x, direct G R F U S A B e x y) ≤ b * (4 / (ε * u)) := by
  by_cases live : y ∈ S
  · refine le_trans (sum_nonpos fun x _ => le_of_not_gt fun pos => ?_) (by positivity)
    obtain ⟨_, _, i, _, core, _⟩ := direct_support pos
    exact zones.out y live i core
  obtain ⟨i, hi⟩ := zones.cover y live
  let T := S.filter fun x => ¬(G.star U x).Nonempty ∧ e x = some i
  have off (x : V) (_ : x ∈ univ) (hx : x ∉ T) : direct G R F U S A B e x y = 0 := by
    refine le_antisymm (le_of_not_gt fun pos => ?_) (direct_nn ..)
    obtain ⟨hs, miss, j, hj, core, _⟩ := direct_support pos
    have eq : j = i := by
      by_contra ne
      exact disjoint_left.mp (zones.dis j i ne) core hi
    exact hx (mem_filter.mpr ⟨hs, miss, eq ▸ hj⟩)
  rw [← sum_subset (subset_univ T) off]
  refine (sum_le_sum fun x _ => law.cap ep up S x y).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (few i) (by positivity)

end SingleLaw
end
end MultiTotal.Walk
