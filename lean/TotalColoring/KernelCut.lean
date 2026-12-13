import TotalColoring.KernelRich
import TotalColoring.KernelCutOrdinaryTransfer

/-! A set with small jump boundary cannot contain many exterior
vertices together with complete paired cores. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)

variable {m b e β ε : ℝ} (t : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)

include h t realized mixed

theorem exterior_few (U : Finset (P.Vertex G L d))
    (whole : ∀ i, P.opposite i ≠ i →
      P.originalCore G L d i ⊆ U ∨ Disjoint (P.originalCore G L d i) U)
    (size : (U.card : ℝ) ≤ 2*m*d)
    (few : Extraction.cut (P.strip G L d (P.host G R)) U ≤ 6*b*(d:ℝ)^2) :
    ((U ∩ P.liveZone G L d).card : ℝ) < e*d/2 := by
  by_contra! many
  have dn := Nat.cast_nonneg (α := ℝ) d
  have fit := size.trans (mul_le_mul_of_nonneg_right t.length dn)
  obtain ⟨exit, card, live⟩ := P.original_cut_transfer G R h.reg realized U fit few whole
  let X := P.originalCutSet G U
  have good : e/4*d ≤ ((X.filter P.exterior).card : ℝ) := by
    unfold X
    linarith only [live, many, mul_le_mul_of_nonneg_right t.ext dn]
  have support (x) (hx : x ∈ X) := ((P.mem_originalCutSet G U x).mp hx).2
  have includePair (i) (hi : P.opposite i ≠ i) (x) (hx : x ∈ P.part i) (inX : x ∈ X) :
      P.part i ⊆ X ∧ P.part (P.opposite i) ⊆ X :=
    (P.original_cut_core G U whole i hi).resolve_right (fun no => disjoint_left.mp no.1 hx inX)
  have gap := mixed X support includePair ((mul_le_mul_of_nonneg_right t.mix dn).trans good)
    (card.trans fit)
  have dp : 0 < (d:ℝ) := by exact_mod_cast h.ready.pos
  have enough : e/4*d ≤ (X.card : ℝ) :=
    good.trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  have cmp := mul_le_mul_of_nonneg_left enough (mul_pos t.base dp).le
  change Extraction.cut G X ≤ _ at exit
  linarith only [gap, exit, cmp, mul_lt_mul_of_pos_right t.gap (sq_pos_of_pos dp)]

theorem rich {C : Type} {F : SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes F C) (c : C)
    (pure : ∀ x, P.aux G L d x → B.free c x)
    (bound : ∀ T : Finset (P.Vertex G L d), (∀ x ∈ T, ¬P.aux G L d x) →
      (∀ i, P.opposite i ≠ i →
        P.originalCore G L d i ⊆ T ∨ Disjoint (P.originalCore G L d i) T) →
      (T.card : ℝ) ≤ 2*m*d → B.count c (T \ P.liveZone G L d) ≤ 12*m*η*d) :
    P.Rich G Q (P.targets G B c) m e b := by
  intro U size many
  by_contra! small
  obtain ⟨T,phys,whole,card,few,limited⟩ :=
    h.rounded realized.regular t.pos t.width t.window t.scale U size small
  have upper := h.exterior_few t realized mixed T whole card few
  linarith only [upper, limited C F B c pure, P.target_upper G B c T,
    bound T phys whole card, many, mul_le_mul_of_nonneg_right t.live (Nat.cast_nonneg d)]

theorem live_rich : P.Rich G Q (P.liveZone G L d) m e b := by
  let B : Oriented.System.Classes Q Unit :=
    ⟨fun _ _ _ => False, fun h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim⟩
  have free (x) : B.free () x := fun _ h => h
  have rule := h.rich t realized mixed B () (fun x _ => free x)
  have mp : 0 < m := by linarith only [t.width,t.pos]
  have ep := h.eta_pos
  have bound (T : Finset (P.Vertex G L d)) :
      B.count () (T \ P.liveZone G L d) ≤ 12*m*η*d := by
    simp [Oriented.System.Classes.count, free]
    positivity
  simpa [targets, free] using
    rule (fun T _ _ _ => bound T)

variable {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)

include early half

theorem targets_rich (c : Fin r) : P.Rich G Q (P.targets G B c) m e b :=
  h.rich t realized mixed B c (clean c) (h.sizes.round_occupied early half c)

end
end TotalColoring.Host.Parts.WalkInput
