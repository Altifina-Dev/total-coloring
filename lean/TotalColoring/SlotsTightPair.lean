import TotalColoring.SlotsTightPairPlan

/-!
# Tight bipartite pieces before vertex coloring

Assign names to slots on each part using the signed boundary discrepancy.
Every permutation within the parts gives the same multiplicities and
the two palettes remain disjoint. With the edges unchanged these facts
give the hypotheses for assigning unused colors.
-/

namespace TotalColoring.Piece

open Finset SimpleGraph Conformability
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d p : ℕ} {a : CoreAllowances} {w : ℝ}

/-- The boundary estimates reserve room for the vertex and unused slots
of every color. No choice of slots or vertex colors is part of the data. -/
structure TightPair (C : Piece G) (B : Paint G d) (a : CoreAllowances) (w : ℝ) (p : ℕ) where
  X : Finset (Fin C.n)
  Y : Finset (Fin C.n)
  shape : C.shape = .bipartite X Y
  nonneg : 0 ≤ w
  small : 101 * w ≤ a.μ
  thin : a.μ * ((p : ℝ) + 6) ≤ 1 / 100
  lower : (1 - 100 * w) * d ≤ ((min X.card Y.card : ℕ) : ℝ)
  upper : ((max X.card Y.card : ℕ) : ℝ) ≤ (1 + 100 * w) * d
  degree : let _ := C.adj
           ∀ x, (1 - a.μ) * d ≤ (C.H.degree x : ℝ)
  left : ∀ c, (C.boundaryCount B X c : ℝ) + 2 * ((p : ℝ) + 6) + p ≤ w * d
  right : ∀ c, (C.boundaryCount B Y c : ℝ) + 2 * ((p : ℝ) + 6) + p ≤ w * d
  correction : ∀ c, (C.discrepancy B X Y c).natAbs ≤ p
  total : ((∑ c, (C.discrepancy B X Y c).natAbs : ℕ) : ℝ) ≤
    11 / 10 * d + 1 / 100 * (max X.card Y.card : ℕ)

namespace TightPair

variable {B : Paint G d} {C : Piece G} (b : C.TightPair B a w p)

noncomputable def required := (∑ c, (C.discrepancy B b.X b.Y c).natAbs) / 2

structure Plan where
  counts : AssignedCore.TightPlan (C.discrepancy B b.X b.Y) b.X.card b.Y.card b.required p
  left : ↥b.X → Fin (d + 2)
  right : ↥b.Y → Fin (d + 2)
  leftCount : ∀ c, (univ.filter fun x => left x = c).card = counts.left c
  rightCount : ∀ c, (univ.filter fun y => right y = c).card = counts.right c

theorem plan (hd : 100 ≤ d) : Nonempty b.Plan := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have tiny := mul_le_mul_of_nonneg_right (b.small.trans a.small) dn
  have wn := mul_nonneg b.nonneg dn
  have low : 9 * d ≤ 10 * min b.X.card b.Y.card := by
    exact_mod_cast (show 9 * (d : ℝ) ≤ 10 * ((min b.X.card b.Y.card : ℕ) : ℝ) by
      linarith only [b.lower, tiny, wn, dn])
  have high : 10 * max b.X.card b.Y.card ≤ 11 * d := by
    exact_mod_cast (show 10 * ((max b.X.card b.Y.card : ℕ) : ℝ) ≤ 11 * (d : ℝ) by
      linarith only [b.upper, tiny, wn, dn])
  have two : 2 * b.required ≤ ∑ c, (C.discrepancy B b.X b.Y c).natAbs := by
    unfold required
    omega
  have le : 2 * (b.required : ℝ) ≤ 11 / 10 * d + 1 / 100 * (max b.X.card b.Y.card : ℕ) :=
    le_trans (by exact_mod_cast two) b.total
  have need : 100 * b.required ≤ 55 * d + max b.X.card b.Y.card := by
    exact_mod_cast (show 100 * (b.required : ℝ) ≤ 55 * d + ((max b.X.card b.Y.card : ℕ) : ℝ) by
      linarith only [le, Nat.cast_nonneg (α := ℝ) (max b.X.card b.Y.card)])
  obtain ⟨t⟩ := AssignedCore.tight_plan_of_le (m := b.X.card) (n := b.Y.card) (s := d / 5)
    (C.discrepancy B b.X b.Y) two b.correction (by omega) (by omega) (by omega)
  obtain ⟨f, hf⟩ := AssignedCore.slot_names (Y := ↥b.X) t.left
    (by rw [Fintype.card_coe]; exact t.sumLeft)
  obtain ⟨g, hg⟩ := AssignedCore.slot_names (Y := ↥b.Y) t.right
    (by rw [Fintype.card_coe]; exact t.sumRight)
  exact ⟨⟨t, f, g, hf, hg⟩⟩

namespace Plan

variable {b} (t : b.Plan)

theorem apart (x : b.X) (y : b.Y) : t.left x ≠ t.right y := by
  intro eq
  have l : 0 < t.counts.left (t.left x) := by
    rw [← t.leftCount]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have r : 0 < t.counts.right (t.left x) := by
    rw [← t.rightCount]
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, eq.symm⟩⟩
  have := t.counts.apart (t.left x)
  omega

theorem capLeft (c) : (univ.filter fun x => t.left x = c).card ≤ p + 6 :=
  (t.leftCount c).trans_le (t.counts.capLeft c)

theorem capRight (c) : (univ.filter fun y => t.right y = c).card ≤ p + 6 :=
  (t.rightCount c).trans_le (t.counts.capRight c)

variable {Q : PartialTotalColoring G (Fin (d + 2))} {u : V → Fin (d + 2)}

private theorem multiplicity (ok : ∀ x, Q.Free x (u x))
    (S : Finset (Fin C.n)) (name : ↥S → Fin (d + 2)) (σ : Equiv.Perm ↥S)
    (placed : ∀ x : S, Q.vertex (C.inclusion x.val) = name (σ x)) (c) :
    (C.assign ok).vertices S c = (univ.filter fun x => name x = c).card := by
  change (S.filter fun x => Q.vertex (C.inclusion x) = c).card = _
  apply card_bij (fun x hx => σ ⟨x, (mem_filter.mp hx).1⟩)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (placed ⟨x, (mem_filter.mp hx).1⟩).symm.trans
      (mem_filter.mp hx).2⟩
  · intro x hx y hy eq
    exact congrArg Subtype.val (σ.injective eq)
  · intro y hy
    obtain ⟨x, rfl⟩ := σ.surjective y
    exact ⟨x.val, mem_filter.mpr ⟨x.property, (placed x).trans (mem_filter.mp hy).2⟩, rfl⟩

theorem input {L : ℝ} {J : ℕ} (σ : Equiv.Perm ↥b.X) (τ : Equiv.Perm ↥b.Y)
    (same : Q.edge = B.edge)
    (left : ∀ x : b.X, Q.vertex (C.inclusion x.val) = t.left (σ x))
    (right : ∀ y : b.Y, Q.vertex (C.inclusion y.val) = t.right (τ y))
    (ok : ∀ x, Q.Free x (u x)) : (C.assign ok).BipartiteInput a L J := by
  let D := C.assign ok
  have hits (S : Finset (Fin C.n)) (c) : D.boundaryCount S c = C.boundaryCount B S c := by
    unfold AssignedCore.boundaryCount AssignedCore.hit boundaryCount Piece.hits
    rw [same]
    rfl
  have eq : D.discrepancy b.X b.Y = C.discrepancy B b.X b.Y := by
    ext c
    unfold AssignedCore.discrepancy discrepancy
    rw [hits, hits]
    rfl
  have l (c) : D.vertices b.X c = t.counts.left c :=
    (multiplicity (C := C) ok b.X t.left σ left c).trans (t.leftCount c)
  have r (c) : D.vertices b.Y c = t.counts.right c :=
    (multiplicity (C := C) ok b.Y t.right τ right c).trans (t.rightCount c)
  let h := ⌊w * d - 2 * ((p : ℝ) + 6) - p⌋₊
  have bound : (h : ℝ) ≤ w * d - 2 * ((p : ℝ) + 6) - p := Nat.floor_le (by
    linarith only [b.left 0, Nat.cast_nonneg (α := ℝ) (C.boundaryCount B b.X 0)])
  refine .tight b.X b.Y b.shape w b.nonneg b.small b.lower b.upper b.degree h (p + 6) p
    ⟨?_, ?_, fun c => (l c).trans_le (t.counts.capLeft c),
      fun c => (r c).trans_le (t.counts.capRight c), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hits]
    exact Nat.le_floor (by linarith only [b.left c])
  · intro c
    rw [hits]
    exact Nat.le_floor (by linarith only [b.right c])
  · intro c
    rw [eq]
    exact b.correction c
  · rw [eq]
    exact b.total
  · obtain ⟨x, y, sum, hx, hy⟩ := t.counts.designated
    apply D.overlap_of_designated b.X b.Y x y
    · unfold AssignedCore.halfDiscrepancy
      rw [eq, sum]
      exact le_rfl
    · intro c
      change x c ≤ (-D.discrepancy b.X b.Y c).toNat ∧ x c ≤ D.vertices b.X c
      rw [eq, l]
      exact hx c
    · intro c
      change y c ≤ (D.discrepancy b.X b.Y c).toNat ∧ y c ≤ D.vertices b.Y c
      rw [eq, r]
      exact hy c
  · push_cast
    exact b.thin
  · push_cast
    linarith only [bound, mul_le_mul_of_nonneg_right (b.small.trans a.small)
      (Nat.cast_nonneg (α := ℝ) d), Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) d]
  · push_cast
    linarith only [bound]

end Plan
end TightPair
end TotalColoring.Piece
