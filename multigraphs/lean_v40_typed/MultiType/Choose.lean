import MultiType.Step
import MultiType.Regions

/-! The trade bound, the incidence estimate and the nonedges all
refer to the same part and its opposite in the extracted host. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Slots Stage MultiTotal.Typed TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "η" => 3*Selection.rate N n
local notation "C" => Fin r ⊕ Fin p


variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)

    (mu : G.mu ≤ 2) (np : 3 ≤ N)
    (tiny : ∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (z^2) c.ρ)
    (size : MultiTotal.Typed.Size N D (z^2) c.ρ)

include concl reg sc late mu np tiny size

set_option maxHeartbeats 3200000 in
theorem area_step (pal : r+p = D+2) (s : X.later.cores) (hs : s ∈ X.remaining c)
    (g : V → (C)) :
    ∃ v u : V → (C), MultiTotal.Typed.Ready (P) A (.inr (X.later.left s))
        (q (X.later.data s).j*D+limit N (z^2)) v u ∧
      (∀ x ∈ X.area c s, ∀ y ∈ X.area c s, G.underlying.Adj x y → v x ≠ v y) ∧
      ∀ x ∈ X.area c s, ∀ y ∉ X.area c s, G.underlying.Adj x y → v x ≠ g y := by
  let i := X.later.left s
  let k := X.later.pair i
  have eq : k.val.1 = s := X.later.pair_core i
  have skip : ¬(T).test s := (mem_filter.mp hs).2
  have other : ¬(T).test k.val.1 := by rwa [eq]
  have geo := X.typed_geometry c s skip mu size.large sc.tiny
  have card : Fintype.card (C) = D+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  obtain ⟨len,le,_⟩ := (X.later.data s).typed.length
  have bound := tiny _ (len.trans le)
  have cut : 1/(n:ℝ) ≤ c.ρ/400 := by
    have low : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have budget := sc.space
    unfold Selection.rate at budget
    linarith only [budget,le_mul_of_one_le_left (by positivity : 0 ≤ 1/(n:ℝ)) low,
      show 0 ≤ 1/(n:ℝ) by positivity]
  have db := X.typed_degree c concl reg k other
  have cb := late.typed k other
  rw [eq] at db cb
  exact MultiTotal.Typed.step (P) (.inr i) A bound size card reg mu geo cut
    (X.typed_degree c concl reg i skip) db (late.typed i skip) cb
    (fun h => (late.paired (.inr i) h).1) g

end
end MultiTotal.Graph.Extraction
