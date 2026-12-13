import TotalColoring.RoundRegion
import TotalColoring.RoundBorder
import TotalColoring.RoundPack

/-! Hit each member of a maximal packing of connected n-sets once.
A surviving connected set meets at most two packed sets. Each can
have at most two adjacent components outside the packing. -/

namespace TotalColoring.Round

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, G.degree x ≤ 2) {n : ℕ}

private def link (R S : Finset V) : Finset (Finset V) :=
  R.powerset.filter fun T => Region G R T ∧ ∃ x ∈ S, ∃ y ∈ T, G.Adj x y

include low in
private theorem link_bound {R S : Finset V} (conn : (G.induce (S : Set V)).Connected)
    (away : Disjoint S R) (small : ∀ T, Region G R T → T.card ≤ n) :
    ((link G R S).biUnion id).card ≤ 2 * n := by
  have data (T) (ht : T ∈ link G R S) := (mem_filter.mp ht).2
  have num : (link G R S).card ≤ 2 := by
    refine outer_count G low conn _ ?_ ?_
    · exact fun U hu T ht => (data U hu).1.separate (data T ht).1
    · exact fun U hu => ⟨away.mono_right (data U hu).1.sub, (data U hu).2⟩
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _T ∈ link G R S, n := sum_le_sum fun T hT => small T (data T hT).1
    _ ≤ 2 * n := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ num

include low in
theorem hit_pack {A : Finset (Finset V)}
    (good : ∀ S ∈ A, S.card = n ∧ (G.induce (S : Set V)).Connected)
    (sep : ∀ U ∈ A, ∀ T ∈ A, U ≠ T → Disjoint U T)
    (maximal : ∀ W : Finset V, (G.induce (W : Set V)).Connected →
      (∀ S ∈ A, Disjoint S W) → W.card < n) {C : Finset V}
    (conn : (G.induce (C : Set V)).Connected) (miss : ∀ S ∈ A, ¬ S ⊆ C) :
    C.card ≤ 6 * n := by
  by_cases none : ∀ S ∈ A, Disjoint S C
  · have := maximal C conn none
    omega
  push Not at none
  obtain ⟨S₀, mem₀, hit₀⟩ := none
  let R := C \ A.biUnion id
  have away (S) (hs : S ∈ A) : Disjoint S R := disjoint_left.mpr fun x hx hr =>
    (mem_sdiff.mp hr).2 (mem_biUnion.mpr ⟨S, hs, hx⟩)
  have short (T) (ht : Region G R T) : T.card ≤ n :=
    (maximal T ht.conn (fun S hs => (away S hs).mono_right ht.sub)).le
  let H := A.filter fun S => ¬ Disjoint C S
  have size : H.card ≤ 2 := by
    refine intersect_count G low conn H ?_ ?_
    · exact fun U hu T ht => sep U (mem_filter.mp hu).1 T (mem_filter.mp ht).1
    · intro S hs
      obtain ⟨ha, hit⟩ := mem_filter.mp hs
      exact ⟨(good S ha).2, hit, miss S ha⟩
  let B (S) := S ∪ (link G R S).biUnion id
  have bound (S) (hs : S ∈ H) : (B S).card ≤ 3 * n := by
    have ha := (mem_filter.mp hs).1
    have linkSize := link_bound G low (good S ha).2 (away S ha) short
    have count := (good S ha).1
    exact (card_union_le _ _).trans (by omega)
  have cover : C ⊆ H.biUnion B := by
    intro x hx
    by_cases inA : x ∈ A.biUnion id
    · obtain ⟨S, hs, hxs⟩ := mem_biUnion.mp inA
      exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hs, not_disjoint_iff.mpr ⟨x, hx, hxs⟩⟩,
        mem_union_left _ hxs⟩
    obtain ⟨T, tx, reg⟩ := region G R (mem_sdiff.mpr ⟨hx, inA⟩)
    obtain ⟨z, zs, zc⟩ := not_disjoint_iff.mp hit₀
    have zt : z ∉ T := fun ht => disjoint_left.mp (away _ mem₀) zs (reg.sub ht)
    obtain ⟨path⟩ := conn.preconnected ⟨x, hx⟩ ⟨z, zc⟩
    obtain ⟨e, _, here, there⟩ := path.exists_boundary_dart {v | v.val ∈ T} tx zt
    let y := e.toProd.2.val
    have yc : y ∈ C := e.toProd.2.property
    have ya : y ∈ A.biUnion id := by
      by_contra out
      exact there (reg.closed here (mem_sdiff.mpr ⟨yc, out⟩) e.adj)
    obtain ⟨S, hs, ys⟩ := mem_biUnion.mp ya
    have tl : T ∈ link G R S :=
      mem_filter.mpr ⟨mem_powerset.mpr reg.sub, reg, y, ys, e.toProd.1.val, here, e.adj.symm⟩
    refine mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hs, not_disjoint_iff.mpr ⟨y, yc, ys⟩⟩, ?_⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨T, tl, tx⟩)
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _S ∈ H, 3 * n := sum_le_sum bound
    _ ≤ 6 * n := by
      rw [sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right (3 * n) size).trans_eq (by omega)

end
end TotalColoring.Round
