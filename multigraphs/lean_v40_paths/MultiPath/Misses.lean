import MultiPath.Joint

/-! Returning the recolored matching names preserves the number of
misses at each live vertex and hence the sum on each exceptional class. -/

namespace MultiTotal.Stage.Joint

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

private theorem missed_eq {X D E : Type} {r : ℕ} (H : Graph X D) (T : Fin r → Finset D)
    {K : Graph X E} (a : K.Painting (Fin r)) (x : X)
    (hit : ∀ j, (H.star (T j) x).Nonempty ↔ a.hit j x) :
    Round.missed H T x = a.freeCount x := by
  unfold Round.missed Painting.freeCount
  exact congrArg Finset.card (filter_congr fun j _ =>
    not_nonempty_iff_eq_empty.symm.trans (not_congr (hit j)))

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r h : ℕ} {Q : G.PadGraphs P N d}
    {γ η u L : ℝ} {F R : Finset (G.padHost P Q).EdgeType}
    {X : Finset (G.PadVertex P N d)} {A B : K → Finset (↥X)} {S : Finset (↥X)}
    {e : (↥X) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "T₀" => fun j => narrow (H) X (T j)

set_option maxHeartbeats 1000000 in
theorem misses (joint : Joint G P Q X A B S e F R r h u γ η L T) :
    (∀ x ∈ live G P N d, (Round.missed (H) T x : ℝ) ≤ allowance d) ∧
    (∀ k, (∑ x ∈ classes G P N d (liftClass (put X) e) k, (Round.missed (H) T x : ℝ)) ≤
      9 * (classes G P N d (liftClass (put X) e) k).card + allowance d) := by
  obtain ⟨C,J,dec,_,_,_,U,_,_,_,miss,cl,_,_,a,ok,back,_⟩ := joint
  have eq (x) (hx : x ∈ live G P N d) :
      Round.missed (H) T x = Round.missed (onHost G P Q C J) U x := by
    rw [← ok.misses x hx]
    exact missed_eq (H) T a x fun j => back.hit j x
  constructor
  · intro x hx
    rw [eq x hx]
    exact miss x
  · intro k
    refine le_trans (sum_le_sum ?_) (cl k)
    intro x hx
    exact (Nat.cast_le.mpr (eq x (mem_filter.mp hx).1).le)

set_option maxHeartbeats 1000000 in
theorem avoid (joint : Joint G P Q X A B S e F R r h u γ η L T) :
    (∀ j, Disjoint ((T₀) j) (narrow (H) X R ∪ narrow (H) X F)) ∧
    (∀ j, (induced (H) X).Matching ((T₀) j)) ∧
    (Pairwise fun i j => Disjoint ((T₀) i) ((T₀) j)) := by
  obtain ⟨C,J,dec,_,_,_,U,_,_,_,_,_,_,_,a,_,back,_⟩ := joint
  refine ⟨?_, fun j => narrow_matching (H) X (back.matching j),
    narrow_pairwise (H) X back.separate⟩
  intro j
  rw [← narrow_union]
  exact narrow_disjoint (H) X (back.avoid j)

end
end MultiTotal.Stage.Joint
