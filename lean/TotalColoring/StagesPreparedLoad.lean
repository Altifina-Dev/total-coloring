import TotalColoring.Prepared

/-! Section 5. On each side of a paired core the boundary load is the
sum of the deficits in degree to the opposite side. The two orientations
use the same witness from the extraction. -/

namespace TotalColoring

open Extraction Host Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε s : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

private theorem opposite_degree {Z : Type} [Fintype Z] {H : SimpleGraph Z}
    [DecidableRel H.Adj] {k j ℓ n : ℕ} {C : CleanCover H d L r σ k}
    {X : Finset (Z ⊕ Z)} (f : Z ↪ V)
    (induced : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) (hx : X ∈ C.P)
    (bounds : CoreBounds C n) (large : Large C X α j ℓ) :
    (∀ x ∈ (C.part X).map f, (1 - α j) * d ≤ degreeTo G ((C.part (C.p X)).map f) x) ∧
    (∀ x ∈ (C.part (C.p X)).map f, (1 - α j) * d ≤ degreeTo G ((C.part X).map f) x) := by
  have side (S T : Finset Z) (incl : S ⊆ C.core X)
      (cross : ∀ u v : C.core X, u.val ∈ S → (C.retainedGraph X).Adj u v → v.val ∈ T) :
      ∀ x ∈ S.map f, (1 - α j) * d ≤ degreeTo G (T.map f) x := by
    intro x h
    obtain ⟨u, hu, rfl⟩ := mem_map.mp h
    let a : C.core X := ⟨u, incl hu⟩
    have sub : ((C.retainedGraph X).neighborFinset a).map (.subtype fun z => z ∈ C.core X) ⊆
        T.filter (H.Adj u) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      have adj := ((C.retainedGraph X).mem_neighborFinset a v).mp hv
      exact mem_filter.mpr ⟨cross a v hu adj, adj.1⟩
    have le := card_le_card sub
    rw [card_map, card_neighborFinset_eq_degree] at le
    rw [degreeTo_map f induced]
    exact (large.degree a).trans (Nat.cast_le.mpr le)
  constructor
  · apply side _ _ subset_union_left
    intro u v hu adj
    rcases adj.2 with e | e
    · exact e.2
    rcases bounds.shape X hx with ⟨same, _⟩ | ⟨_, sep⟩
    · rw [same]
      exact e.1
    exact (disjoint_left.mp sep hu e.2).elim
  · apply side _ _ subset_union_right
    intro u v hu adj
    rcases adj.2 with e | e
    · rcases bounds.shape X hx with ⟨same, _⟩ | ⟨_, sep⟩
      · simpa only [same] using e.2
      exact (disjoint_left.mp sep e.1 hu).elim
    exact e.1

variable [Fintype V]

theorem Prepared.paired_load (data : Prepared G d μ w L r ε σ α K J A P parts)
    (reg : G.IsRegularOfDegree d) (lp : 1 ≤ L) (sp : 0 < s) (small : 2 * ε ≤ L / s)
    (tiny : ∀ j, 3 ≤ j → j ≤ J → α j * (L + 2) ≤ L / s)
    (positive : ∀ j, 3 ≤ j → 0 < α j) :
    ∀ i, data.f.family.opposite i ≠ i → (data.f.family.load G i : ℝ) ≤ L / s * (d : ℝ) ^ 2 := by
  intro i ne
  have order := data.f.bounds.size i
  have eq := data.f.family.load_eq G reg i
  suffices limit : ∑ x ∈ i.2.val.1, ((d : ℝ) - degreeTo G i.2.val.2 x) ≤
      L / s * (d : ℝ) ^ 2 by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at limit
    change (data.f.family.load G i : ℝ) + ∑ x ∈ i.2.val.1, degreeTo G i.2.val.2 x =
      i.2.val.1.card * (d : ℝ) at eq
    linarith only [eq, limit]
  change (i.2.val.1.card : ℝ) ≤ (L + 2) * d at order
  clear eq
  rcases i with ⟨S | W, ⟨p, hp⟩⟩
  · rcases hp with rfl | rfl <;> exact (ne rfl).elim
  change p = data.q W ∨ p = (data.q W).swap at hp
  change (p.1.card : ℝ) ≤ (L + 2) * d at order
  change ∑ x ∈ p.1, ((d : ℝ) - degreeTo G p.2 x) ≤ _
  rcases (data.good W).origin with tight | big
  · obtain ⟨_, _, _, _, _, _, left, right⟩ := tight
    have scale : 2 * ε * (d : ℝ) ^ 2 ≤ L / s * (d : ℝ) ^ 2 :=
      mul_le_mul small le_rfl (sq_nonneg _) (div_nonneg (by linarith only [lp]) sp.le)
    rcases hp with rfl | rfl
    · exact left.boundary.trans scale
    · exact right.boundary.trans scale
  obtain ⟨_, Z, _, H, _, f, n, k, C, X, induced, hx, _, bounds, fst, snd, j, ℓ, lo, hi, large⟩ := big
  obtain ⟨left, right⟩ := opposite_degree f induced hx bounds large
  rw [← fst, ← snd] at left right
  have deg : ∀ x ∈ p.1, (1 - α j) * d ≤ degreeTo G p.2 x := by
    rcases hp with rfl | rfl
    · exact left
    · exact right
  have pos := positive j lo
  calc
    _ ≤ ∑ _x ∈ p.1, α j * d := sum_le_sum fun x h => by linarith only [deg x h]
    _ = (p.1.card : ℝ) * (α j * d) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (L + 2) * d * (α j * d) := mul_le_mul_of_nonneg_right order (by positivity)
    _ = α j * (L + 2) * (d : ℝ) ^ 2 := by ring
    _ ≤ L / s * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (tiny j lo hi) (sq_nonneg _)

end TotalColoring
