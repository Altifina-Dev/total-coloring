import TotalColoring.RestoreMean
import TotalColoring.RestoreLocal
import TotalColoring.RestoreTail

/-! All the required upper estimates can be satisfied together.
The threshold uses only the incidence exponent and the common
upper bound on the means divided by the degree parameter. -/

namespace TotalColoring.Restore

open Finset Split Selection
open scoped Classical
noncomputable section

def owners {V : Type} [DecidableEq V] (T : Finset (V × V)) := T.image Prod.fst

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {o : P → V} {U : P → Finset V} {q : V → ℕ} {b : ℝ} {d p : ℕ}

def support (o : P → V) (T : Finset (V × V)) := univ.filter fun i => o i ∈ owners T

omit [Fintype V] in
theorem Buckets.small (B : Buckets o U q b) (low : ∀ x, q x ≤ d)
    (T : Finset (V × V)) (few : T.card ≤ d ^ p) :
    (support o T).card ≤ d ^ (p + 1) := by
  let row (x : V) := univ.filter fun i => o i = x
  have sub : support o T ⊆ (owners T).biUnion row := by
    intro i hi
    exact mem_biUnion.mpr ⟨o i, (mem_filter.mp hi).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _x ∈ owners T, d := sum_le_sum fun x _ => (B.size x).trans_le (low x)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, pow_succ]
      exact Nat.mul_le_mul_right _ (card_image_le.trans few)

set_option maxHeartbeats 800000 in
theorem pick (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
      [DecidableEq P] {o : P → V} {U : P → Finset V} {q : V → ℕ} {b : ℝ},
      Buckets o U q b → (∀ x, q x ≤ d) → ∀ A : Finset (Finset (V × V)),
      (∀ T ∈ A, T.card ≤ d ^ p) → (∀ x, (A.filter fun T => x ∈ owners T).card ≤ d ^ p) →
      (∀ T ∈ A, budget q b T ≤ C * d) →
      ∃ f : P → V, (∀ i, f i ∈ U i) ∧
        (∀ x, ((issued o f).filter fun e => e.1 = x).card = q x) ∧
        ∀ T ∈ A, ((T ∩ issued o f).card : ℝ) ≤ budget q b T + err d := by
  obtain ⟨N, risk⟩ := tail (p + 1) C cp
  refine ⟨max 4 N, ?_⟩
  intro d hd V P _ _ _ _ o U q b B low A size few cap
  obtain ⟨big, high⟩ := max_le_iff.mp hd
  let E (T : Finset (V × V)) (f : P → V) :=
    budget q b T + err d < ((@Finset.filter P (fun i => (o i, f i) ∈ T)
      (fun _ => Classical.propDecidable _) univ).card : ℝ)
  have loc (T) : Depends (support o T) (E T) := by
    intro f g agree
    have eq : (@Finset.filter P (fun i => (o i, f i) ∈ T)
        (fun _ => Classical.propDecidable _) univ) =
        @Finset.filter P (fun i => (o i, g i) ∈ T) (fun _ => Classical.propDecidable _) univ := by
      ext i
      by_cases h : o i ∈ owners T
      · simp only [mem_filter, agree i (mem_filter.mpr ⟨mem_univ _, h⟩)]
      · have out (x : V) : (o i, x) ∉ T := fun mem => h (mem_image_of_mem Prod.fst mem)
        simp [out]
    unfold E
    rw [eq]
  have readers (i) : (A.filter fun T => i ∈ support o T).card ≤ d ^ (p+1) := by
    simp only [support, mem_filter, mem_univ, true_and]
    exact (few (o i)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have tail' (T) (ht : T ∈ A) :
      B.draw.law.prob (E T) * (d:ℝ)^(2*(p+1)+2) ≤ 1 := by
    have est := risk d high B.draw (fun i a => (o i, a) ∈ T) (budget q b T)
    apply est
    · refine le_trans (le_of_eq ?_) (B.mean T)
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro a _
      by_cases h : (o i, a) ∈ T <;> simp [h]
    · exact cap T ht
  obtain ⟨f, pos, ok⟩ := avoid (p+1) big B.draw A (support o) E loc
    (fun T ht => B.small low T (size T ht)) readers tail'
  refine ⟨f, B.mem pos, B.issued_count pos, ?_⟩
  intro T ht
  rw [B.test_count pos T]
  have z := le_of_not_gt (ok T ht)
  refine le_trans (le_of_eq ?_) z
  have eq : (univ.filter fun i => (o i, f i) ∈ T) =
      @Finset.filter P (fun i => (o i, f i) ∈ T) (fun _ => Classical.propDecidable _) univ := by
    ext
    simp
  rw [eq]

end
end TotalColoring.Restore
