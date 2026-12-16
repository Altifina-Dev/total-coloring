import MultiTotalNext.PadMatching
import MultiTotalNext.PadTests
import MultiTotalNext.RoundOdd

/-!
## The two matchings before taking copies

The exceptional set Y is exactly the set with degree loss two. It will
therefore index the artificial edges. We control its intersection with
each full neighborhood, each doubled neighborhood, each padding graph
and both sides of each padding graph.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {X Z : I → Type}
    [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]

structure PadDeletion [DecidableEq V] [DecidableEq E] (G : Graph V E)
    (A : ∀ i, (X i ⊕ Z i) ↪ V) (N d : ℕ) (M B : Finset E) (Y : Finset V) : Prop where
  first : G.Matching M
  second : G.Matching B
  disjoint : Disjoint M B
  degree : ∀ x, (G.star (M ∪ B) x).card = if x ∈ Y then 2 else 1
  neighbors : ∀ x, ((Y ∩ (G.view univ).neighborFinset x).card : ℝ) ≤ 2 * scale d
  doubles : ∀ x, ((Y ∩ G.twinNeighbors x).card : ℝ) ≤ 2 * scale d
  blocks : ∀ i, ((Y ∩ padSet A i).card : ℝ) ≤ 2003 * N * scale d
  sides : ∀ p, ((Y ∩ padSide A p).card : ℝ) ≤ 2003 * N * scale d

theorem pad_deletions (N : ℕ) (np : 0 < N) (β : ℝ) (bp : 0 < β) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E I : Type} [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E] [Fintype I] {X Z : I → Type}
      [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
      (G : Graph V E) (A : ∀ i, (X i ⊕ Z i) ↪ V),
      (∀ x, G.deg x = d) → G.mu ≤ 2 → G.HostGap d N β →
      Separate A → (∀ i, Fintype.card (X i ⊕ Z i) ≤ 2001 * N * d) →
      ∃ (M B : Finset E) (Y : Finset V), G.PadDeletion A N d M B Y := by
  obtain ⟨D, choose⟩ := Factor.remove_matchings N np β bp
  refine ⟨max D 2, ?_⟩
  intro d hd V E I _ _ _ _ _ X Z _ _ G A reg mu gap sep size
  obtain ⟨low, two⟩ := max_le_iff.mp hd
  obtain ⟨M, B, Y, m, b, dis, loss, tests, small⟩ :=
    choose d low G (G.padTests A) reg mu gap (G.padTests_size A np reg size)
      (G.padTests_load A sep reg two) (G.padTests_nbr A)
  refine ⟨M, B, Y, m, b, dis, loss, ?_, ?_,
    fun i => tests _ (G.padTests_whole A i), fun p => tests _ (G.padTests_side A p)⟩
  · intro x
    exact small _ (G.padTests_nbr A x)
      ((Nat.le_add_right _ _).trans ((G.neighbor_load x).trans (reg x).le))
  · intro x
    exact small _ (G.padTests_twin A x)
      ((Nat.le_add_left _ _).trans ((G.neighbor_load x).trans (reg x).le))

/-- The deletion theorem applied to the concrete output of the padding
construction. The degree threshold depends only on the gap and scale. -/
theorem padHost_deletions (N : ℕ) (np : 0 < N) (β : ℝ) (bp : 0 < β) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
      (G : Graph V E) (P : Parts I V) (J : G.PadGraphs P N d),
      (∀ i, PadSpec N d (G.padDemand P N d i) (J i)) →
      (∀ x, (G.padHost P J).deg x = d) → (G.padHost P J).mu ≤ 2 →
      (G.padHost P J).HostGap d N β →
      ∃ M B Y, (G.padHost P J).PadDeletion (G.padEmbed P N d) N d M B Y := by
  obtain ⟨D, choose⟩ := pad_deletions N np β bp
  refine ⟨D, ?_⟩
  intro d hd V E I _ _ _ G P J pads reg mu gap
  exact choose d hd _ _ reg mu gap (G.padEmbed_sep P N d) (fun i => (pads i).order)

end
end MultiTotal.Graph
