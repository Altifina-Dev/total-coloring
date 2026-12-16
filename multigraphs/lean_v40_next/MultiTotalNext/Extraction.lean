import MultiTotalNext.SelectedTest
import MultiTotalNext.PieceWalks

/-! Common extraction for Sections 5 and 14. The maximum packing is taken
outside the distinguished first family. Every later core here comes with
its type certificate, even if it is subsequently classified as tight or small. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]

structure Extraction (D n N J : ℕ) (α : ℕ → ℝ) (r a β γ : ℝ) where
  bound : G.delta ≤ D
  positive : 0 < D
  A : Finset (Finset V)
  first : FirstFamily G.underlying D r a A
  later : G.Selection D n N J α β γ (univ \ covered A)

theorem extraction {t n N : ℕ} (ht : 0 < t) (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), 0 < D → G.delta ≤ D → G.mu ≤ t → ∀ r a γ : ℝ, 10 < γ*n →
        0 < r → 160*r ≤ a → a ≤ 1/4 → Nonempty (G.Extraction D n N J α r a β γ) := by
  obtain ⟨J,hJ,β,hb,bs,choose⟩ := select_cores ht hn hN α pos
  refine ⟨J,hJ,β,hb,bs,?_⟩
  intro V E _ _ G _ D dp bound mult r a γ gp rp scale small
  obtain ⟨A,first⟩ := G.first_family bound dp rp scale small
  obtain ⟨later⟩ := choose G D dp bound mult γ gp (univ \ covered A)
  exact ⟨⟨bound,dp,A,first,later⟩⟩

namespace Extraction

variable {G} {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction D n N J α r a β γ)

theorem outside (T : X.later.Tests) (S : Finset V) (hs : S ∈ X.A) :
    Disjoint (X.later.absorb T).available S :=
  disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_covered.mpr ⟨S,hs,hy⟩)

theorem old (S : Finset V) (hs : S ∈ X.A) (i : X.later.idx) :
    Disjoint (X.later.part i) S :=
  disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (X.later.inside i hx)).2 (mem_covered.mpr ⟨S,hs,hy⟩)

theorem first_bounds {S : Finset V} (hs : S ∈ X.A) :
    |(S.card:ℝ)-D| ≤ 100*r*D ∧
    ((G.boundary S).card:ℝ) ≤ 100*r*D^2 ∧
    ∀ x ∈ S, (1-a)*D ≤ ((G.star (G.inside S) x).card:ℝ) :=
  ⟨(X.first.core S hs).size, G.first_cut X.bound (X.first.core S hs),
    fun _ hx => G.first_inside (X.first.core S hs) hx⟩

end Extraction

end
end MultiTotal.Graph
