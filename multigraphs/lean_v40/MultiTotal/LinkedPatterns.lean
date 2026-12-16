import MultiTotal.LinkedRows

/-!
# Partitions and distinct factors

A function C on the ordered positions represents the partition into its
nonempty fibers. The leader of a position is the least position in that
fiber. This convention applies equally to partitions and object sequences.
-/

namespace MultiTotal.Linked

open Finset
open scoped Classical
noncomputable section

abbrev Pos (j : ℕ) := Fin (j + 1)

variable {j : ℕ} {α Q : Type} (C : Pos j → α)

def leader (i : Pos j) : Pos j :=
  (univ.filter fun k => C k = C i).min' ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

def firsts : Finset (Pos j) := univ.filter fun i => leader C i = i

def Matches (x : Pos j → Q) : Prop := ∀ i k, x i = x k ↔ C i = C k

theorem same (i : Pos j) : C (leader C i) = C i := by
  have mem : leader C i ∈ univ.filter (fun k => C k = C i) :=
    min'_mem (univ.filter fun k => C k = C i) ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact (mem_filter.mp mem).2

theorem earliest {i k : Pos j} (h : C k = C i) : leader C i ≤ k :=
  min'_le (univ.filter fun t => C t = C i) k (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem leader_eq {i k : Pos j} : leader C i = leader C k ↔ C i = C k := by
  constructor
  · intro h
    exact (same C i).symm.trans ((congrArg C h).trans (same C k))
  · intro h
    exact le_antisymm (earliest C ((same C k).trans h.symm)) (earliest C ((same C i).trans h))

@[simp] theorem mem_firsts {i : Pos j} : i ∈ firsts C ↔ leader C i = i := by
  simp [firsts]

theorem first_iff {i : Pos j} : i ∈ firsts C ↔ ∀ k < i, C k ≠ C i := by
  rw [mem_firsts]
  constructor
  · intro eq k hk h
    exact hk.not_ge (eq ▸ earliest C h)
  · intro h
    exact (earliest C (i := i) rfl).eq_or_lt.resolve_right
      fun lt => h _ lt (same C i)

theorem first_zero : 0 ∈ firsts C :=
  (first_iff C).mpr fun _ lt => (lt.not_ge (Fin.zero_le _)).elim

theorem prior {i : Pos j} (hn : i ∉ firsts C) : leader C i < i :=
  lt_of_le_of_ne (earliest C rfl) (fun eq => hn ((mem_firsts C).mpr eq))

theorem distinct_product (p : Q → ℝ) {x : Pos j → Q} (h : Matches C x) :
    (∏ i ∈ firsts C, p (x i)) = ∏ q ∈ univ.image x, p q := by
  have inj : Set.InjOn x ↑(firsts C) := by
    intro i hi k hk he
    exact ((mem_firsts C).mp hi).symm.trans
      (((leader_eq C).mpr ((h i k).mp he)).trans ((mem_firsts C).mp hk))
  have eq : (firsts C).image x = univ.image x := by
    apply Subset.antisymm (image_mono x (subset_univ _))
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    have mem : leader C i ∈ firsts C :=
      (mem_firsts C).mpr ((leader_eq C).mpr (same C i))
    exact mem_image.mpr ⟨_, mem, (h _ _).mpr (same C i)⟩
  rw [← eq, prod_image inj]

theorem matches_leader {x : Pos j → Q} {c : Pos j → Pos j}
    (h : leader x = c) : Matches c x := by
  subst c
  exact fun _ _ => (leader_eq x).symm

end
end MultiTotal.Linked
