import MultiFixedColor.Area
import MultiType.Filled

/-! Assign the untested cores in sequence, preserving both labels
on every tight and small part and the exterior vertex labels. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Slots Stage MultiTotal.Typed TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν t ε θ₂ : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

set_option maxHeartbeats 4400000 in
theorem fixed_all_colors (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = D)
    (late : X.FixedColors c p r t θ₂ ν q A f) (np : 3 ≤ N)
    (tiny : ∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (z^2) c.ρ)
    (size : MultiTotal.Typed.Size N D (z^2) c.ρ)
    (tp : 0 < t) (ts : t ≤ 1/40) (rho : c.ρ ≤ t/100)
    (rate : 3*Selection.rate N n ≤ t/100)
    (pay : ∀ i, 3 ≤ i → 10^6*((N:ℝ)+5)^2*(MultiTotal.Typed.cap N:ℝ)*α i ≤ c.ρ*t ∧
      10000*((N:ℝ)+5)*α i ≤ c.ρ*t ∧ q i ≤ t/10)
    (tail : limit N (z^2) ≤ t*D/10)
    (pal : r+p = D+2) {v u : V → (C)} (target : X.TargetColors c A f v u) :
    ∃ g w, X.AllColors c q A f g w ∧
      ∀ i, X.targetPart c i → ∀ x ∈ (P).part i, g x = v x ∧ w x = u x := by
  let goal (s : X.later.cores) :=
    MultiTotal.Typed.Ready (P) A (.inr (X.later.left s)) (q (X.later.data s).j*D+limit N (z^2))
  obtain ⟨g,w,fixed,proper,all⟩ := MultiTotal.Typed.sequence G.underlying (X.area c)
    (X.remaining c) goal (X.areas_disjoint c)
    (fun s {_ _ _ _} lg rw' h => MultiTotal.Typed.Ready.congr lg rw' (show goal s _ _ from h))
    (X.fixed_area_step c concl reg late np tiny size tp ts rho rate pay tail pal)
    (X.start c f v) u (X.start_proper c target)
  have keep (i) (hi : X.targetPart c i) (x) (hx : x ∈ (P).part i) : g x = v x ∧ w x = u x := by
    have old := fixed x (X.targets_out c hi hx)
    rw [X.start_part c i hx] at old
    exact old
  have earlier := X.preserve c target keep
  have outer (x : ↥((Z).exterior G D)) : g x.val = f x :=
    (fixed x.val (X.exterior_out c x.property)).1.trans (X.start_exterior c x.val x.property v)
  have current := X.individual c (A := A) (q := q) (v := g) (u := w) all
  refine ⟨g,w,⟨outer,proper,?_,earlier,current,?_⟩,keep⟩
  · intro x
    by_cases out : (P).exterior x
    · have mem := (X.parts_exterior c x).mp out
      have eq : g x = f ⟨x,mem⟩ := outer ⟨x,mem⟩
      rw [eq]
      exact late.free ⟨x,mem⟩
    unfold Parts.exterior at out
    push Not at out
    obtain ⟨i,hi⟩ := out
    rcases i with S|i
    · exact (earlier.available _ (X.first_target c S) x hi).1
    by_cases test : (T).test i.val.1
    · exact (earlier.available _ ((X.later_target c i).mpr test) x hi).1
    exact ((current i test).free x (mem_union_left _ hi)).1
  · intro i skip x hx
    have valid := (current i skip).free x (mem_union_left _ hx)
    have card : Fintype.card (C) = D+2 := by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
    obtain ⟨eq,_⟩ := palette_size G (P) A reg card g w (.inr i) x hx valid.1 valid.2
    refine ⟨eq,?_⟩
    rw [eq]
    have sum := congrArg (Nat.cast : ℕ → ℝ) ((G.kept_degree (P) hx).trans (reg x))
    rw [Nat.cast_add] at sum
    linarith only [sum,X.fixed_typed_degree c concl reg i skip x hx]

end
end MultiTotal.Graph.Extraction
