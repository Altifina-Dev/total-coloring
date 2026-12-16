import MultiType.Preserve
import MultiType.Choose
import MultiType.Sequence

/-! All core vertices are now colored. The exterior coloring and
every deletion on a tight or small core are preserved. -/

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


structure AllColors (q : ℕ → ℝ)
    (A : (G.spanning (G.keptEdges (P))).Painting (C))
    (f : ↥((Z).exterior G D) → C) (v u : V → (C)) : Prop where
  exterior : ∀ x : ↥((Z).exterior G D), v x.val = f x
  proper : ∀ x y, G.underlying.Adj x y → v x ≠ v y
  free : ∀ x, ¬A.hit (v x) x
  target : X.TargetColors c A f v u
  typed : ∀ i : X.later.idx, ¬(T).test i.val.1 →
    MultiTotal.Typed.Ready (P) A (.inr i) (q (X.later.data i.val.1).j*D+limit N (z^2)) v u
  sizes : ∀ i : X.later.idx, ¬(T).test i.val.1 → ∀ x ∈ (P).part (.inr i),
    (Slots.palette A v u x).card = (G.star (G.retainedPart (P) (.inr i)) x).card ∧
    ((D:ℝ)+2) - (Slots.palette A v u x).card ≤ α (X.later.data i.val.1).j*D+2

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)
    (mu : G.mu ≤ 2) (np : 3 ≤ N)
    (tiny : ∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (z^2) c.ρ)
    (size : MultiTotal.Typed.Size N D (z^2) c.ρ)

theorem individual {v u : V → (C)}
    (all : ∀ s ∈ X.remaining c, MultiTotal.Typed.Ready (P) A (.inr (X.later.left s))
      (q (X.later.data s).j*D+limit N (z^2)) v u)
    (i : X.later.idx) (skip : ¬(T).test i.val.1) :
    MultiTotal.Typed.Ready (P) A (.inr i) (q (X.later.data i.val.1).j*D+limit N (z^2)) v u := by
  have one := all i.val.1 (mem_filter.mpr ⟨mem_univ _,skip⟩)
  rcases X.index_sides i with eq|eq
  · rwa [← eq] at one
  · have other : MultiTotal.Typed.Ready (P) A (.inr (X.later.pair (X.later.left i.val.1)))
        (q (X.later.data i.val.1).j*D+limit N (z^2)) v u := one.flip
    rwa [← eq] at other

include concl reg sc late mu np tiny size

set_option maxHeartbeats 4400000 in
theorem all_colors (pal : r+p = D+2) {v u : V → (C)} (target : X.TargetColors c A f v u) :
    ∃ g w, X.AllColors c q A f g w ∧
      ∀ i, X.targetPart c i → ∀ x ∈ (P).part i, g x = v x ∧ w x = u x := by
  let goal (s : X.later.cores) :=
    MultiTotal.Typed.Ready (P) A (.inr (X.later.left s)) (q (X.later.data s).j*D+limit N (z^2))
  obtain ⟨g,w,fixed,proper,all⟩ := MultiTotal.Typed.sequence G.underlying (X.area c)
    (X.remaining c) goal (X.areas_disjoint c)
    (fun s {_ _ _ _} lg rw' h => MultiTotal.Typed.Ready.congr lg rw' (show goal s _ _ from h))
    (X.area_step c concl reg sc late mu np tiny size pal)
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
    linarith only [sum,X.typed_degree c concl reg i skip x hx]

end
end MultiTotal.Graph.Extraction
