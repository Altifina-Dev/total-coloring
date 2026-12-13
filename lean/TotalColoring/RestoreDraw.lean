import TotalColoring.RestoreSelect
import TotalColoring.RestoreBuckets
import Mathlib.Data.Fintype.Sigma

/-! Choose q(x) distinct neighbors at each x. The denominator b in
the test estimate is supported by |S(x)| ≥ b+q(x).
The available sets need not have the same size. -/

namespace TotalColoring.Restore

open Finset Split
open scoped Classical
noncomputable section

def Choices {V : Type} [DecidableEq V] (S : V → Finset V) (q : V → ℕ)
    (R : Finset (V × V)) :=
  (∀ e ∈ R, e.2 ∈ S e.1) ∧ (∀ x, (R.filter fun e => e.1 = x).card = q x)

theorem choose (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (S : V → Finset V) (q : V → ℕ) (b : ℝ), 0 < b → (∀ x, b + q x ≤ (S x).card) →
      (∀ x, q x ≤ d) → ∀ A : Finset (Finset (V × V)),
      (∀ T ∈ A, T.card ≤ d ^ p) → (∀ x, (A.filter fun T => x ∈ owners T).card ≤ d ^ p) →
      (∀ T ∈ A, budget q b T ≤ C * d) →
      ∃ R : Finset (V × V), Choices S q R ∧
        ∀ T ∈ A, ((T ∩ R).card : ℝ) ≤ budget q b T + err d := by
  obtain ⟨D, ready⟩ := pick p C cp
  refine ⟨D, ?_⟩
  intro d hd V _ _ S q b pos room low A size few cap
  choose B spec using fun x => buckets (S x) (q x) pos (room x)
  let P := (x : V) × Fin (q x)
  let o (i : P) := i.1
  let U (i : P) := B i.1 i.2
  have data : Buckets o U q b := by
    refine ⟨pos, ?_, fun i => ((spec i.1).1 i.2).2.1, fun i => ((spec i.1).1 i.2).2.2, ?_⟩
    · intro x
      symm
      rw [← Fintype.card_fin (q x), ← card_univ]
      apply card_bij (fun i _ => (⟨x, i⟩ : P))
      · exact fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact fun _ _ _ _ eq => by simpa using eq
      · rintro ⟨y, i⟩ hi
        have eq : y = x := (mem_filter.mp hi).2
        subst y
        exact ⟨i, mem_univ _, rfl⟩
    · rintro ⟨x, i⟩ ⟨y, j⟩ eq ne
      change x = y at eq
      subst y
      exact (spec x).2 (fun h => ne (by change i = j at h; rw [h]))
  obtain ⟨f, valid, count, ok⟩ := ready d hd data low A size few cap
  refine ⟨issued o f, ⟨?_, count⟩, ok⟩
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  exact ((spec i.1).1 i.2).1 (valid i)

end
end TotalColoring.Restore
