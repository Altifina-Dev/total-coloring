import MultiTotalNext.PadBuild

/-!
The auxiliary matching and the padding graphs are simple. In each
overlay, every new edge has an endpoint that was isolated before that
overlay, so the positive bound on the original multiplicities persists.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] (G : Graph V E) {μ N d : ℕ}

theorem overlay_simple_mult (H : SimpleGraph V) (mp : 0 < μ) (hm : G.mu ≤ μ)
    (fresh : ∀ x y, H.Adj x y → G.deg x = 0 ∨ G.deg y = 0) :
    (G.overlay (simpleNames H)).mu ≤ μ := by
  apply overlay_mu G _ hm ((simpleNames_mu H).trans mp)
  intro e
  apply eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨_, _, ha, hb⟩ := mem_filter.mp hf
  have pos (v : V) (hv : G.Inc v f) : 0 < G.deg v :=
    card_pos.mpr ⟨f, G.mem_star.mpr ⟨mem_univ _, hv⟩⟩
  rcases fresh _ _ (simpleNames_adj H e) with h | h
  · exact (pos _ ha).ne' h
  · exact (pos _ hb).ne' h

theorem padBase_mult {X Y : Type} [Fintype X] [Fintype Y] (L : Finset E)
    (peer : X → X) (inv : Function.Involutive peer) (fixed : ∀ x, peer x ≠ x)
    (mp : 0 < μ) (hm : G.mu ≤ μ) :
    (G.padBase L peer inv fixed Y).mu ≤ μ := by
  apply overlay_simple_mult _ _ mp ((G.liftCopies_mu L).trans hm)
  rintro (x | p | a) (y | q | b) adj <;> try exact False.elim adj
  exact Or.inl (G.liftCopies_new L _)

theorem padded_mult {X Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
    (A : ∀ i, (X i ⊕ Z i) ↪ V) (J : ∀ i, SimpleGraph (X i ⊕ Z i))
    {h : ∀ i, X i → ℕ} (mp : 0 < μ) (hm : G.mu ≤ μ)
    (pads : ∀ i, PadSpec N d (h i) (J i))
    (short : ∀ i z, G.deg (A i (.inr z)) = 0) : (G.padded A J).mu ≤ μ := by
  apply overlay_simple_mult _ _ mp hm
  rintro _ _ ⟨i, x, y, rfl, rfl, adj⟩
  rcases x with x | z
  · rcases y with y | z
    · have cross := (pads i).bipartite.mem_of_adj adj
      simp at cross
    · exact Or.inr (short i z)
  · exact Or.inl (short i z)

variable [Fintype I] (P : Parts I V)

theorem padHost_mult (J : G.PadGraphs P N d) (mp : 0 < μ) (hm : G.mu ≤ μ)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i)) :
    (G.padHost P J).mu ≤ μ := by
  have base : (G.nonvirtual P N d).mu ≤ μ := G.padBase_mult _ _ _ _ mp hm
  exact padded_mult _ _ _ mp base pads (G.nonvirtual_short P)

theorem fixed_padHost (r : Ready N d) (reg : ∀ v, G.deg v = d)
    (bounds : G.PadBounds P N d) (mp : 0 < μ) (hm : G.mu ≤ μ) :
    ∃ J : G.PadGraphs P N d,
      (∀ i, PadSpec N d (G.padDemand P N d i) (J i)) ∧
      (∀ v, (G.padHost P J).deg v = d) ∧ (G.padHost P J).mu ≤ μ := by
  obtain ⟨J, pads⟩ := G.padBlocks P r reg bounds
  refine ⟨J, pads, ?_, G.padHost_mult P J mp hm pads⟩
  exact padded_deg _ _ _ (G.padEmbed_sep P N d) pads (G.nonvirtual_long P)
    (G.nonvirtual_short P) (G.nonvirtual_out P reg)

end MultiTotal.Graph
