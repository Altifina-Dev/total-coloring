import MultiRestore.Demand
import MultiRestore.Outcome
import MultiRestore.Room

/-! Delete original names after a full selection. The remaining
degree and all the directed estimates refer to the same choices.
The incoming choices still to be replaced are counted individually. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

open Division Division.Frame

variable {J C : Type} {p q k g N : ℕ} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {P : Plan G J p} {Z : Frame P C}
    {A : Finset E} {F : Fin q → Finset E} {H : Finset (Finset V)}
    {W U : Finset (Finset E)} (s : Z.Selection F k N H W U)

variable {T : Finset (Request V E)} {j : ℕ} {γ a : ℝ} {D : Finset E}

theorem delete_after_stage (h : Z.Supply A F k)
    (sc : Scale Z.D N q Z.μ g j γ) (sz : Z.n = N*Z.D)
    (fam : Family G D (P.X ∪ P.W) T Z.D N Z.μ g j)
    (one : ∀ x ∈ P.X ∪ P.W, {x} ∈ H) (all : tests G (P.X ∪ P.W) T Z.D ⊆ H)
    (reg : ∀ x ∈ P.X ∪ P.W, (G.star A x).card = g)
    (few : ∀ x ∈ P.X ∪ P.W, ((G.star (A \ D) x).card:ℝ) ≤ a)
    (qg : q ≤ g) (small : (q:ℝ)+a ≤ (g:ℝ)/4) :
    let B := A \ univ.biUnion s.kept
    let m := need G (P.X ∪ P.W) s.kept
    ∃ Q, Chosen G B D (P.X ∪ P.W) T m Q Z.D N q Z.μ γ ∧
      univ.biUnion Q ⊆ B ∩ D ∧
      (∀ x, ((G.star (univ.biUnion Q) x).card:ℝ) ≤ 20*err Z.D) ∧
      ∀ x ∈ P.X ∪ P.W, (G.star (B \ univ.biUnion Q) x).card +
        (incoming G Q x \ Q x).card = g-q := by
  intro B m
  have demand := selection_demand s h sc sz one all
  have past (x : V) (hx : x ∈ P.X ∪ P.W) : ((G.star (B \ D) x).card:ℝ) ≤ a := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (few x hx)
    apply filter_subset_filter
    intro e he
    exact mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
  have reg' (x : V) (hx : x ∈ P.X ∪ P.W) : (G.star B x).card = g-q + m x :=
    residual s h qg x hx (reg x hx)
  obtain ⟨Q,chosen⟩ := choose sc fam demand
    (room G B D m (P.X ∪ P.W) qg reg' past small)
  exact ⟨Q,chosen,erased_subset chosen.erase,
    fun x => erase_bound chosen.erase x (demand.point x),
    fun x hx => erased_regular chosen.erase (reg' x hx)⟩

end
end MultiTotal.Restore
