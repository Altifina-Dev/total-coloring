import TotalColoring.OddPalette
import TotalColoring.OddBinary

/-! At a palette division, jointly control the missed vertices in
every neighborhood. Only the vertices missing a color before that
division are exposed to the signs. -/

namespace TotalColoring.EvenHost

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {L : ℝ} (D : Sampling d L) (hL : 1 ≤ L) (reg : G.IsRegularOfDegree d)

include D hL reg

theorem Sampling.halve_good (M : Classes G C) (one : single M) (pair : C ≃ I × Bool) :
    ∃ N : Classes G I, single N ∧ ∀ x,
      ((missed N ∩ G.neighborFinset x).card : ℝ) ≤
        (missed M ∩ G.neighborFinset x).card / 2 + error d := by
  obtain ⟨B, inst, v, bit, two, realize⟩ := halve M one pair
  let _ := inst
  let U (x : V) := univ.filter fun y : missed M => G.Adj x y.val
  have sub (x) : (U x).card ≤ (missed M ∩ G.neighborFinset x).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ eq => Subtype.ext eq)
    intro y hy
    exact mem_inter.mpr ⟨y.property, (G.mem_neighborFinset x _).mpr (mem_filter.mp hy).2⟩
  have size (x) : (U x).card ≤ d :=
    (sub x).trans ((card_le_card inter_subset_right).trans
      ((G.card_neighborFinset_eq_degree x).trans_le (reg x).le))
  have load (y : missed M) : (univ.filter fun x => y ∈ U x).card ≤ d := by
    refine le_trans (card_le_card ?_) ((G.card_neighborFinset_eq_degree y.val).trans_le
      (reg y.val).le)
    exact fun x hx => (G.mem_neighborFinset y.val x).mpr
      (G.symm.symm _ _ (mem_filter.mp (mem_filter.mp hx).2).2)
  have bridge {W : Type} [Fintype W] {P : W → Prop} (d₁ d₂ : DecidablePred P) :
      (@Finset.filter W P d₁ univ).card ≤ (@Finset.filter W P d₂ univ).card := by
    rw [Subsingleton.elim d₁ d₂]
  obtain ⟨f, good⟩ := D.binary hL U size
    (fun y => (bridge _ _).trans (load y)) v bit two
  obtain ⟨N, thin, same⟩ := realize f
  refine ⟨N, thin, fun x => ?_⟩
  let Y := (U x).filter fun y => f (v y) = bit y
  have inc : missed N ∩ G.neighborFinset x ⊆ Y.image Subtype.val := by
    intro y hy
    obtain ⟨hit, adj⟩ := mem_inter.mp hy
    obtain ⟨mem, eq⟩ := (same y).mp hit
    exact mem_image.mpr ⟨⟨y,mem⟩, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, (G.mem_neighborFinset x y).mp adj⟩, eq⟩, rfl⟩
  exact (Nat.cast_le.mpr ((card_le_card inc).trans card_image_le)).trans
    ((good x).trans (add_le_add_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (sub x)) (by norm_num)) _))

end
end TotalColoring.EvenHost
