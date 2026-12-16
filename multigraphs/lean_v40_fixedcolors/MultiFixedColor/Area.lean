import MultiFixedColor.AreaStep

/-! All tests for assigning a remaining core use the corresponding
two parts of the extraction and the same painting of the kept edges. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Slots Stage MultiTotal.Typed TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν t ε θ₂ : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

set_option maxHeartbeats 3200000 in
theorem fixed_area_step (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = D)
    (late : X.FixedColors c p r t θ₂ ν q A f) (_np : 3 ≤ N)
    (tiny : ∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (z^2) c.ρ)
    (size : MultiTotal.Typed.Size N D (z^2) c.ρ)
    (tp : 0 < t) (ts : t ≤ 1/40) (rho : c.ρ ≤ t/100)
    (rate : 3*Selection.rate N n ≤ t/100)
    (pay : ∀ i, 3 ≤ i → 10^6*((N:ℝ)+5)^2*(MultiTotal.Typed.cap N:ℝ)*α i ≤ c.ρ*t ∧
      10000*((N:ℝ)+5)*α i ≤ c.ρ*t ∧ q i ≤ t/10)
    (tail : limit N (z^2) ≤ t*D/10)
    (pal : r+p = D+2) (s : X.later.cores) (hs : s ∈ X.remaining c) (g : V → (C)) :
    ∃ v u : V → (C), MultiTotal.Typed.Ready (P) A (.inr (X.later.left s))
        (q (X.later.data s).j*D+limit N (z^2)) v u ∧
      (∀ x ∈ X.area c s, ∀ y ∈ X.area c s, G.underlying.Adj x y → v x ≠ v y) ∧
      ∀ x ∈ X.area c s, ∀ y ∉ X.area c s, G.underlying.Adj x y → v x ≠ g y := by
  let i := X.later.left s
  let k := X.later.pair i
  have eq : k.val.1 = s := X.later.pair_core i
  have skip : ¬(T).test s := (mem_filter.mp hs).2
  have other : ¬(T).test k.val.1 := by rwa [eq]
  have geo := X.fixed_typed_geometry c concl s skip size.large tp ts rate
  have card : Fintype.card (C) = D+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  obtain ⟨len,le,_⟩ := (X.later.data s).typed.length
  have bound := tiny _ (len.trans le)
  obtain ⟨pair,short,fee⟩ := pay _ (len.trans le)
  have db := X.fixed_typed_degree c concl reg k other
  have cb := late.typed k other
  rw [eq] at db cb
  exact FixedColor.step (P) (.inr i) A bound size card reg geo tp ts rho pair short fee tail
    (X.fixed_typed_degree c concl reg i skip) db (late.typed i skip) cb
    (X.area_ordinary c concl late i) (groupedFlag (X.grouping (T)) (.inr i))
    (fun h => (late.paired (.inr i) h).1) (X.area_wide c concl i) g

end
end MultiTotal.Graph.Extraction
