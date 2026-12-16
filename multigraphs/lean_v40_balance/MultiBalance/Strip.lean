import MultiBalance.StripPainting
import MultiBalance.StripGeometry

/-! Initial coloring for Theorem 5.3. It agrees with the early
matchings on every retained name. At each paired part its coverage
is the boundary count of that color. A recoloring on the same names
preserves the original number of misses at every live vertex. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

private theorem coverage_match {X V E D : Type} {H : Type} {G₁ : Graph V E}
    {G₂ : Graph V H} (A : G₂.Painting D) (s : Finset X) (f : X ↪ V)
    (j : D) (M : Finset E) (thin : G₁.Matching M)
    (hit : ∀ x ∈ s, A.hit j (f x) ↔ (G₁.star M (f x)).Nonempty) :
    A.coverage (s.map f) j = ∑ x : ↥s, (G₁.star M (f x.val)).card := by
  let w (x : X) := (G₁.star M (f x)).card
  have eq : (∑ x : ↥s, (G₁.star M (f x.val)).card) = ∑ x ∈ s, w x := sum_attach _ w
  rw [Painting.coverage,card_filter,sum_map,eq]
  refine sum_congr rfl fun x hx => ?_
  have pos : A.hit j (f x) ↔ 0 < w x := (hit x hx).trans card_pos.symm
  change (if A.hit j (f x) then 1 else 0) = w x
  split
  next h => exact Nat.le_antisymm (pos.mp h) (thin _)
  next h => exact (Nat.eq_zero_of_not_pos (mt pos.mpr h)).symm

private theorem restricted_colors {W F X K : Type} {s : ℕ} (H : Graph W F) (z : X ↪ W)
    (U M : Fin s → Finset F) (D : Finset F) (L : Finset W) (P : Parts K X)
    (thin : ∀ i, H.Matching (U i)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (sub : ∀ e ∈ D, ∃ i, e ∈ U i) (old : ∀ j, M j ⊆ U j)
    (full : ∀ x ∈ L, ∀ e, H.Inc x e → ∀ i, e ∈ U i → e ∈ D)
    (part : ∀ i, P.opposite i ≠ i → ∀ x ∈ P.part i, ∀ e, H.Inc (z x) e →
      ∀ j, (e ∈ D ∧ e ∈ U j ↔ e ∈ M j)) :
    ∃ A : (H.spanning D).Painting (Fin s), (∀ e j, A.color e = j ↔ e.val ∈ U j) ∧
      (∀ x ∈ L, ∀ j, A.hit j x ↔ (H.star (U j) x).Nonempty) ∧
      ∀ i, P.opposite i ≠ i → ∀ j, A.coverage ((P.part i).map z) j =
        ∑ x : ↥(P.part i), (H.star (M j) (z x.val)).card := by
  obtain ⟨A,col⟩ := Graph.paint_subset thin dis sub
  refine ⟨A,col,?_,?_⟩
  · intro x hx j
    exact A.hit_subset col x j (U j) fun e inc =>
      ⟨And.right,fun he => ⟨full x hx e inc j he,he⟩⟩
  intro i hi j
  have cap : H.Matching (M j) := fun v =>
    (card_le_card (filter_subset_filter (H.Inc v) (old j))).trans (thin j v)
  exact coverage_match A (P.part i) z j (M j) cap fun x hx =>
    A.hit_subset col (z x) j (M j) fun e inc => part i hi x hx e inc j

private theorem fixed_misses {W F K : Type} [Fintype F] {s : ℕ} {R : Graph W F}
    (H : Graph W K) (U : Fin s → Finset K) (A T : R.Painting (Fin s)) (x : W)
    (hit : ∀ j, T.hit j x ↔ (H.star (U j) x).Nonempty) :
    (univ.filter fun j => ¬ A.hit j x).card = Round.missed H U x := by
  rw [A.miss_total_eq T,Round.missed]
  apply congrArg Finset.card
  ext j
  simp only [mem_filter,hit,not_nonempty_iff_eq_empty]

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U : Fin r → Finset (↥C ⊕ J.edgeSet))

local notation "B" => onHost G P Q C J
local notation "R" => stripped G P Q C J U

variable (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
      (side G P N d true) (side G P N d false) x y)
    (thin : ∀ j, (onHost G P Q C J).Matching (U j))
    (dis : Pairwise fun i j => Disjoint (U i) (U j))

include pads safe thin dis

theorem strip_colors :
    ∃ A : (R).Painting (Fin r), (∀ e j, A.color e = j ↔ e.val ∈ U j) ∧
      (∀ x ∈ live G P N d, ∀ j, A.hit j x ↔ ((B).star (U j) x).Nonempty) ∧
      ∀ i, P.opposite i ≠ i → ∀ j,
        A.coverage ((P.part i).map Function.Embedding.inl) j =
          boundaryCount G P Q C J U i j := by
  refine restricted_colors (B) Function.Embedding.inl U (usedBase G P Q C J U)
    (strip G P Q C J U) (live G P N d) P thin dis
    (fun _ he => ((mem_strip G P Q C J U).mp he).1) (fun _ => inter_subset_left) ?_ ?_
  · intro x hx e inc j he
    exact (mem_strip G P Q C J U).mpr ⟨⟨j,he⟩,keep_live G P Q C J pads safe hx inc⟩
  · intro i hi x hx e inc j
    have eq := keep_paired G P Q C J pads safe hi hx (e := e) inc
    exact ⟨fun h => mem_inter.mpr ⟨h.2,eq.mp ((mem_strip G P Q C J U).mp h.1).2⟩,
      fun h => ⟨(mem_strip G P Q C J U).mpr ⟨⟨j,(mem_inter.mp h).1⟩,eq.mpr (mem_inter.mp h).2⟩,
        (mem_inter.mp h).1⟩⟩

theorem strip_misses (A : (R).Painting (Fin r)) (x) (hx : x ∈ live G P N d) :
    (univ.filter fun j => ¬ A.hit j x).card = Round.missed (B) U x := by
  obtain ⟨T,_,hit,_⟩ := strip_colors G P Q C J U pads safe thin dis
  exact fixed_misses (B) U A T x (hit x hx)

theorem strip_total (A : (R).Painting (Fin r)) (i : I) (hi : P.opposite i ≠ i) :
    (∑ j, A.coverage ((P.part i).map Function.Embedding.inl) j) =
      ∑ j, boundaryCount G P Q C J U i j := by
  obtain ⟨T,_,_,covered⟩ := strip_colors G P Q C J U pads safe thin dis
  rw [A.coverage_total_eq T]
  exact sum_congr rfl fun j _ => covered i hi j

theorem strip_degree (x) (hx : x ∈ live G P N d) :
    (R).deg x + Round.missed (B) U x = r := by
  obtain ⟨A,_⟩ := strip_colors G P Q C J U pads safe thin dis
  have eq := card_filter_add_card_filter_not (s := univ) (fun j => A.hit j x)
  rw [A.hit_card,strip_misses G P Q C J U pads safe thin dis A x hx,
    card_univ,Fintype.card_fin] at eq
  exact eq

end
end MultiTotal.Stage
