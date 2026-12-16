import MultiAccounting.LabelsPlan
import MultiGrouped.Theorem

/-! A grouped host with a boundary label and the exact high set
recorded in addition to the existing incidence classes. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

structure Setup.ExactLabels (R : Setup B S p) : Prop where
  high : R.plan.W = Division.high (B.sites U).exterior ((B.sites U).loads (S.graph B)) d μ
  boundary : ∀ x, ∃ i, ∀ e, R.plan.lab x e i = true ↔
    ∃ q, S.name q = e ∧ (¬P.exterior (G.a q.val) ∨ ¬P.exterior (G.b q.val))

section Build

variable [Fintype F] [DecidableRel G.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η τ : ℝ}

theorem build_exact_layout [Fintype I] (B : Packing C G μ d θ) (S : Support C G H A d)
    (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests) (W M : Finset F)
    (j : ℕ) (g b : ℝ) (hp : 0 < τ) (mp : 0 < μ)
    (reg : ∀ x, G.deg x = d) (hm : H.mu ≤ μ)
    (pad : Padding C H W N d μ)
    (ext : ∀ x, P.exterior x → x ∈ (Y.later.absorb L).exterior G d)
    (body : ∀ i, ∃ t, C.body i = Y.later.enlarged_union L {t})
    (size : ∀ i, (d:ℝ)/(2*μ) ≤ (C.body i).card ∧ ((C.body i).card:ℝ) ≤ 1.06*d)
    (weight : ∀ i, Grouping.weight (P := P) G (C.body i) ≤ 2*η*d^2) :
    ∃ Z : Built B S Y L W M j g b η τ, Z.setup.ExactLabels := by
  obtain ⟨K,boundary⟩ := exact_classes B S W M hp Y.positive reg
  obtain ⟨Z,h,high⟩ := (B.sites U).exact_plan (S.graph B) K.lab Y.positive mp
  let R : Setup B S (⌈400/τ⌉₊+8) := ⟨Z,K.lab,h,W,K.virt,K.art,N,j,g,b,η,β⟩
  refine ⟨⟨R,K,h.labels,rfl,rfl,R.values,R.layout reg hm pad ext body size weight⟩,high,?_⟩
  change ∀ x, ∃ i, ∀ e, Z.lab x e i = true ↔
    ∃ q, S.name q = e ∧ (¬P.exterior (G.a q.val) ∨ ¬P.exterior (G.b q.val))
  rw [h.labels]
  exact boundary

end Build

end
end MultiTotal.Graph

namespace MultiTotal.Graph.Extraction

open Finset TotalColoring.Host Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {N d : ℕ}

variable [DecidableEq V] [DecidableRel G.underlying.Adj]
    {n m μ : ℕ} {α : ℕ → ℝ} {β γ r a θ η τ : ℝ} (X : G.Extraction d n N m α r a β γ)
    (L : X.later.Tests)

set_option maxHeartbeats 1800000 in
theorem grouped_host_exact (c : Cutoffs N n) (j : ℕ) (g b : ℝ)
    (parts : X.later.FixedPartBounds c L a (fixedScale μ))
    (reg : ∀ x, G.deg x = d) (mp : 0 < μ) (hm : G.mu ≤ μ)
    (ready : Ready N d) (large : 100*μ ≤ d)
    (hr : 100*r ≤ 1) (ha : a ≤ 1/10000) (small : a ≤ 1/(100*μ:ℝ))
    (tiny : 2*c.θ ≤ 1/(100*μ:ℝ)) (tc : c.θ ≤ θ) (tp : 0 < θ)
    (scale : 3*rate N n ≤ η) (hp : 0 < τ) :
    ∃ Z : X.Host L μ j g b θ η τ, Z.built.setup.ExactLabels := by
  let C := X.grouping L
  obtain ⟨B⟩ := C.packing G mp X.positive tp reg (X.group_point L c parts tc)
  obtain ⟨Q,pads,degree,mult⟩ := G.fixed_padHost C.pads ready reg
    (G.padBounds_subParts _ C.K C.opp (X.pad_bounds L c parts hr ha)) mp hm
  have padding := C.padding G Q pads mp large (X.pad_point L c parts small tiny)
  obtain ⟨built,labels⟩ := build_exact_layout B (C.support G Q degree) X L (G.virt C.pads Q)
    (G.ports C.pads Q) j g b hp mp reg mult padding (fun x => (X.group_exterior L x).mp)
    (fun i => ⟨_,X.group_body L i⟩) (X.group_size L c parts) (X.group_weight L scale)
  exact ⟨⟨B,Q,pads,degree,mult,built⟩,labels⟩

end
end MultiTotal.Graph.Extraction
