import MultiEarly.Estimates

/-! In Step 6 a neighborhood test only needs to cover real jumps
of the reserve. Some names in the expanded graph serve only to
restore the original graph for a cut comparison. They are absent
from the reserve, and impose no neighborhood test here. -/

namespace MultiTotal.Shortcut

open Finset
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

structure ActiveTests (G : Graph V E) (R : Finset E)
    (A B : I → Finset V) (W : Finset (Finset V)) : Prop where
  neighbors : ∀ x, ∃ Y ∈ W, ∀ y, (R ∩ G.bundle x y).Nonempty → y ∈ Y
  parts : ∀ i, ∃ Y ∈ W, A i ∪ B i ⊆ Y

structure ActiveSites (G : Graph V E) (R : Finset E) (A B : I → Finset V)
    (P : Layout V E I J) (W : Finset (Finset V)) (d N : ℕ) : Prop where
  upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d
  degree : ∀ x, (G.star R x).card ≤ d
  size : ∀ i, ((P.part i).card : ℝ) ≤ 4002*(N:ℝ)*d
  dis : Pairwise fun i j => Disjoint (P.part i) (P.part j)
  avoid : ActiveTests G R A B W
  watch : ∀ i, ∃ Z ∈ W, P.part i ⊆ Z

theorem ActiveTests.core_le {G : Graph V E} {R : Finset E} {A B : I → Finset V}
    {W : Finset (Finset V)} (tests : ActiveTests G R A B W) {a : ℝ} {Y : Finset V}
    (few : ∀ Z ∈ W, ((Z ∩ Y).card : ℝ) ≤ a) (i : I) :
    (((A i ∪ B i) ∩ Y).card : ℝ) ≤ a := by
  obtain ⟨Z,hZ,sub⟩ := tests.parts i
  exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter sub (Subset.refl _)))).trans (few Z hZ)

end
end MultiTotal.Shortcut
