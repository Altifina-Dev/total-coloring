import TotalColoring.SplitHalf

/-! A short even piece gets one sign. An arbitrary half of the
remaining even graph contributes the only error term. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {E W : Type} [DecidableEq E]

def score (P : Finset (Finset E)) (a : Finset E → (E → Prop) → ℝ)
    (f : Finset E → Bool) (p : E → Prop) :=
  ∑ b ∈ P, if f b then a b p else -a b p

structure Pieces (R : W → E → Prop) (A : Finset E) (m : ℕ) where
  rest : Finset E
  sub : rest ⊆ A
  sparse : Sparse R rest m
  blocks : Finset (Finset E)
  small : ∀ b ∈ blocks, b ⊆ A ∧ b.Nonempty ∧ b.card ≤ m
  a : Finset E → (E → Prop) → ℝ
  bound : ∀ b ∈ blocks, ∀ p, |a b p| ≤ mass b p
  total : ∀ p, ∑ b ∈ blocks, mass b p ≤ mass A p
  choose : ∀ f, ∃ U, Half R A U ∧
    ∀ p, |deviation A U p - score blocks a f p| ≤ mass rest p / 2

variable {R : W → E → Prop} {A B U : Finset E} {m : ℕ}

omit [DecidableEq E] in
theorem leftover (short : Sparse R A m) (hu : Half R A U) : Nonempty (Pieces R A m) := by
  refine ⟨⟨A, Subset.refl _, short, ∅, by simp, fun _ _ => 0, by simp,
    fun p => by simpa using mass_nn A p, fun f => ⟨U, hu, fun p => ?_⟩⟩⟩
  simpa [score] using dev_bound hu.1 p

theorem Pieces.add (D : Pieces R B m) (sep : Disjoint A B)
    (pos : A.Nonempty) (size : A.card ≤ m) (hu : Half R A U) : Nonempty (Pieces R (A ∪ B) m) := by
  let a (b : Finset E) := if b = A then deviation A U else D.a b
  have out : A ∉ D.blocks := by
    intro hit
    obtain ⟨x, hx⟩ := pos
    exact disjoint_left.mp sep hx ((D.small _ hit).1 hx)
  have old (b) (hb : b ∈ D.blocks) : a b = D.a b :=
    ite_eq_right (show b ≠ A from fun eq => out (eq ▸ hb))
  have eq (f p) :
      score (insert A D.blocks) a f p =
        (if f A then deviation A U p else -deviation A U p) + score D.blocks D.a f p := by
    unfold score
    rw [sum_insert out, show a A = deviation A U from ite_eq_left rfl]
    congr 1
    exact sum_congr rfl fun b hb => by rw [old b hb]
  refine ⟨⟨D.rest, D.sub.trans subset_union_right, D.sparse, insert A D.blocks, ?_,
    a, ?_, ?_, ?_⟩⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | hit
    · exact ⟨subset_union_left, pos, size⟩
    · exact ⟨(D.small b hit).1.trans subset_union_right, (D.small b hit).2⟩
  · intro b hb p
    rcases mem_insert.mp hb with same | hit
    · subst b
      rw [show a A = deviation A U from ite_eq_left rfl]
      linarith only [dev_bound hu.1 p, mass_nn A p]
    · rw [old b hit]
      exact D.bound b hit p
  · intro p
    rw [sum_insert out, mass_union sep]
    exact add_le_add le_rfl (D.total p)
  · intro f
    obtain ⟨T, ht, ok⟩ := D.choose f
    cases yes : f A
    · refine ⟨(A \ U) ∪ T, hu.flip.union ht sep, fun p => ?_⟩
      rw [eq, yes, dev_union hu.flip.1 ht.1 sep, dev_flip hu.1]
      simpa only [Bool.false_eq_true, ite_false, add_sub_add_left_eq_sub] using ok p
    · refine ⟨U ∪ T, hu.union ht sep, fun p => ?_⟩
      rw [eq, yes, dev_union hu.1 ht.1 sep]
      simpa only [ite_true, add_sub_add_left_eq_sub] using ok p

theorem decompose [Fintype W] [DecidableEq W] (l r : E → W) (apart : ∀ e f, l e ≠ r f)
    (A : Finset E) (even : EvenSet (incidence l r) A) (m : ℕ) :
    Nonempty (Pieces (incidence l r) A m) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : Sparse (incidence l r) A m
    · exact leftover h (split_even l r apart A even).choose_spec
    unfold Sparse at h
    push Not at h
    obtain ⟨B, sub, ev, pos, len⟩ := h
    have smaller : A \ B ⊂ A := by
      obtain ⟨x, hx⟩ := pos
      exact ⟨sdiff_subset, fun bad => (mem_sdiff.mp (bad (sub hx))).2 hx⟩
    have remain : EvenSet (incidence l r) (A \ B) := by
      intro x
      have eq := deg_union (incidence l r) (apart_diff A B) x
      rw [union_sdiff_of_subset sub] at eq
      have a := Nat.even_iff.mp (even x)
      have b := Nat.even_iff.mp (ev x)
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨D⟩ := ih _ smaller remain
    obtain ⟨U, hu⟩ := split_even l r apart B ev
    have answer := D.add (apart_diff A B) pos len (U := U) hu
    rwa [union_sdiff_of_subset sub] at answer

end
end TotalColoring.Split
