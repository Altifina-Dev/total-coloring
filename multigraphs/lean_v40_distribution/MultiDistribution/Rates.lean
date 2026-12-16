import MultiDistribution.Budget
import MultiDistribution.Home

/-! Regular vertices lose only the current artificial edges
when the comparison is restricted to their own copy. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph V E} {P : Layer G I} {Q : Copies P C} {Z : Cells Q}

theorem Copies.Valid.current (q : Q.Valid) (h : P.Base) (x : V) (hx : x ∈ P.M) :
    (G.star Q.H x).card ≤ P.k := by
  rw [← h.reg x hx]
  exact card_le_card fun _ he => G.mem_star.mpr ⟨q.sub (G.mem_star.mp he).1,(G.mem_star.mp he).2⟩

theorem Copies.Valid.parallel (q : Q.Valid) (h : P.Base) (x : V) (hx : x ∈ P.M)
    (y : V) (hy : y ∈ P.M) : (G.bundle x y ∩ Q.H).card ≤ P.μ :=
  (card_le_card (inter_subset_inter (Subset.refl _) q.sub)).trans (h.mult x hx y hy)

theorem Copies.Valid.degree_error (q : Q.Valid) (h : P.Base) (v : Z.Valid)
    (x : V) (hx : x ∈ P.M) :
    |((G.star Q.H x).card:ℝ)/P.k - ((G.star Z.A x).card:ℝ)/P.D| ≤ Q.ε := by
  have kp : 0 < (P.k:ℝ) := by exact_mod_cast h.kp
  have dp : 0 < (P.D:ℝ) := by exact_mod_cast h.dp
  have sum : G.star (P.F \ Q.H) x ∪ G.star Q.H x = G.star P.F x := by
    unfold Graph.star
    rw [← filter_union,sdiff_union_of_subset q.sub]
  have sep : Disjoint (G.star (P.F \ Q.H) x) (G.star Q.H x) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp (G.mem_star.mp h₁).1).2 (G.mem_star.mp h₂).1
  have count := card_union_of_disjoint sep
  rw [sum,h.reg x hx] at count
  have eq : ((G.star (P.F \ Q.H) x).card:ℝ) + (G.star Q.H x).card = P.k :=
    by exact_mod_cast count.symm
  rw [v.old x hx,div_self dp.ne',abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ kp,div_le_iff₀ kp]
  constructor
  · linarith only [eq,q.removed x hx]
  · have le : ((G.star Q.H x).card:ℝ) ≤ P.k := Nat.cast_le.mpr (q.current h x hx)
    linarith only [le,mul_nonneg q.en kp.le]

variable [Fintype I]

noncomputable def Cells.changes (Z : Cells Q) (J : Finset I) (X : Finset V) :=
  Z.exceptional J X ∪ Z.Y X

omit [Fintype E] [DecidableEq E] in
theorem Cells.changes_sub (Z : Cells Q) (J : Finset I) (X : Finset V) :
    Z.changes J X ⊆ X ∪ Z.high J := by
  intro x hx
  simp only [changes,exceptional,Y,mem_union,mem_sdiff,mem_inter] at hx ⊢
  tauto

theorem Cells.changes_reg (Z : Cells Q) (v : Z.Valid) (J : Finset I) (X : Finset V)
    (sub : X ⊆ P.M) : Z.changes J X ⊆ P.M :=
  union_subset (Z.exceptional_sub v J X sub) (sdiff_subset.trans sub)

end MultiTotal.Distribution.Layer
