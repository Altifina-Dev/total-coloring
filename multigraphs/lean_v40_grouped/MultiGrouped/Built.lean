import MultiGrouped.Class
import MultiGrouped.Plan
import MultiGrouped.Layout
import MultiComparison.Theorem

/-! Initial data, with the original names and all class labels still
available to subsequent stages. The home and distinguished shore are
chosen once, before the reserve or any test family. -/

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

variable [Fintype F] [DecidableRel G.underlying.Adj]
    {n N m j : ℕ} {α : ℕ → ℝ} {β γ r a g b η τ : ℝ} {Y : G.Extraction d n N m α r a β γ}
    {L : Y.later.Tests} {W M : Finset F}

structure Built (B : Packing C G μ d θ) (S : Support C G H A d)
    (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests) (W M : Finset F)
    (j : ℕ) (g b η τ : ℝ) where
  setup : Setup B S (⌈400/τ⌉₊+8)
  classes : Classes B S W M τ
  labels : setup.plan.lab = classes.lab
  virtual : setup.W = W
  gap : setup.frame.g = g
  values : setup.frame.Values N j b η β
  layout : setup.frame.Layout Y L η θ

theorem build_layout [Fintype I] (B : Packing C G μ d θ) (S : Support C G H A d)
    (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests) (W M : Finset F)
    (j : ℕ) (g b : ℝ) (hp : 0 < τ) (mp : 0 < μ)
    (reg : ∀ x, G.deg x = d) (hm : H.mu ≤ μ)
    (pad : Padding C H W N d μ)
    (ext : ∀ x, P.exterior x → x ∈ (Y.later.absorb L).exterior G d)
    (body : ∀ i, ∃ t, C.body i = Y.later.enlarged_union L {t})
    (size : ∀ i, (d:ℝ)/(2*μ) ≤ (C.body i).card ∧ ((C.body i).card:ℝ) ≤ 1.06*d)
    (weight : ∀ i, Grouping.weight (P := P) G (C.body i) ≤ 2*η*d^2) :
    Nonempty (Built B S Y L W M j g b η τ) := by
  obtain ⟨K⟩ := classes B S W M hp Y.positive reg
  obtain ⟨Z,h⟩ := (B.sites U).plan (S.graph B) K.lab Y.positive mp
  let R : Setup B S (⌈400/τ⌉₊+8) := ⟨Z,K.lab,h,W,K.virt,K.art,N,j,g,b,η,β⟩
  exact ⟨⟨R,K,h.labels,rfl,rfl,R.values,R.layout reg hm pad ext body size weight⟩⟩

end
end MultiTotal.Graph
