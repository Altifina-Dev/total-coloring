import MultiProjection.Pull
import MultiProjection.GroupSlice
import MultiProjection.Tail

/-! Drop the new artificial graph and count the slots that have
moved from the unused stock into the working graph. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers TotalColoring.Split Iteration
open scoped Classical
noncomputable section

open Switch
open TotalColoring.Restore (Copies)

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ}
    [Fintype E] [Fintype J] [DecidableEq J] [Fintype I] {k l : ℕ} {z : ℝ}
    {x : Batch T A L Z H N j (2^l) k b} {Q : V → Finset E} {K U : Finset E}
    {r : V → ℕ} [NeZero T.D]

set_option maxHeartbeats 1300000 in
theorem back (h : Regular P L Z H T.D N a)
    (c : Effect T L Z w A O S H g j l N k b z x Q K U r)
    (idx : V → Option (Fin p))
    (rest :
      let R := (A \ univ.biUnion x.sel.kept) \ univ.biUnion Q
      let B := artificial T.D r
      let T' := enlarge T B idx
      let A' := active (Copies T.D) ((R \ K) ∪ U) (univ : Finset (JoinName T.D r))
      let S' := Layers.copies (Copies T.D) (JoinName T.D r) (S \ U)
      let L' := fun ki : Copies T.D × I => (L ki.2).map (put ki.1)
      let Z' := fun ki : Copies T.D × I => (Z ki.2).map (put ki.1)
      ∃ (M : Fin t → _), ∃ D, Result T' L' Z' (fun ki => w ki.2) (repeatTests (Copies T.D) H)
        A' S' N s b η (20*z) M D) :
    ∃ (M : Fin t → _), ∃ D, Tail T L Z w H (A \ univ.biUnion x.sel.kept) S
      N s (2^l) b η (20*z) M D := by
  obtain ⟨M,D,res⟩ := rest
  let k₀ : Copies T.D := Classical.choice inferInstance
  have sliced := res.pack.slice k₀
  have deg := artificial_degree T.D r c.low k₀
  have zero : ∀ y, y ∉ P.X ∪ P.W → (artificial T.D r).deg (k₀,y) = 0 :=
    fun y hy => (deg y).trans (c.switched.off y hy)
  obtain ⟨total,gap⟩ := group_slice res k₀ zero
  refine ⟨_,_,⟨?_,sliced.disjoint,sliced.degree,sliced.pairs⟩,?_,?_,?_,total,gap⟩
  · intro j
    exact (sliced.subset j).trans (c.switched.inside.trans
      (union_subset_union sdiff_subset (Subset.refl _)))
  · intro y
    refine le_trans (used_erase G _ sliced.disjoint S U y) ?_
    rw [used_slice G (artificial T.D r)]
    have fee := (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (r y))).trans
      (c.switched.budget y)
    apply (add_le_add (res.slots (k₀,y)) fee).trans_eq
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rfl
  · intro Y hy
    refine regular_slice res k₀ Y hy ?_
    simp only [deg]
    exact regular_erased c h Y hy
  · intro i
    refine side_slice res k₀ i ?_
    simp only [deg,← Nat.cast_sum,← Nat.cast_add]
    exact c.switched.total i

end
end MultiTotal.Projection
