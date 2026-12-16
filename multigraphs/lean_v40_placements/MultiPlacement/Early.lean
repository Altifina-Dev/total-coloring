import MultiPlacement.EarlyNames
import MultiPlacement.EarlyPaint

/-! Pull back the early classes and the remaining edges together.
At exterior vertices the count equality applies separately to every
class and also to the remaining edges. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I : Type} {P : Parts I V} [Fintype E] [DecidableEq E]

theorem Early.two {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d p r : ℕ} {M : Fin r → Finset E} {D : Finset E}
    {Z : Finset V} {L : Finset (Finset V)} {θ ε ν : ℝ} {f : V → Option (Fin r)}
    (h : Early G P M D Z L d p θ ε ν f) (two : 2 ≤ p) (outside : ∀ x ∈ Z, P.exterior x) :
    ∀ x ∈ Z, f x = none → (G.spanning D).deg x + 2 = p := by
  intro x hx none
  rw [G.spanning_deg,h.late x (outside x hx) none,Nat.sub_add_cancel two]

section Transfer

variable {W F : Type} [DecidableEq F]

def Transfers (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (H : Graph W F) (R : Finset F) (S : Finset W) (v : V ↪ W) (d : ℕ)
    (pull : Finset F → Finset E) : Prop :=
  ∀ {J K : Type} {r p : ℕ} {O : Finset F} {U Y M : Fin r → Finset F}
    {A B : J → Finset W} {L₀ : Shortcut.Layout W F J K}
    {Z : Finset V} {L : Finset (Finset V)} {η g κ δ θ ε ν : ℝ} {paint : W → Option (Fin r)},
    Shortcut.Early H O U A B L₀ S G.underlying Z L v d η g κ δ θ ε ν Y M paint →
    (∀ c, M c ⊆ R) →
    (∀ y ∈ S, paint y = none → (H.star (R \ univ.biUnion M) y).card = p - 2) →
    Early G P (fun c => pull (M c)) (pull (R \ univ.biUnion M)) Z L d p θ ε ν (paint ∘ v)

theorem transfers (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (H : Graph W F) (R : Finset F) (S : Finset W) (v : V ↪ W) (d : ℕ)
    (pull : Finset F → Finset E)
    (sub : ∀ Y, pull Y ⊆ G.keptEdges P)
    (left : ∀ {r : ℕ} (M : Fin r → Finset F),
      pull (R \ univ.biUnion M) = G.keptEdges P \ univ.biUnion (fun c => pull (M c)))
    (one : ∀ {Y}, H.Matching Y → G.Matching (pull Y))
    (dis : ∀ {Y D}, Disjoint Y D → Disjoint (pull Y) (pull D))
    (live : ∀ x, P.exterior x → v x ∈ S)
    (star : ∀ Y ⊆ R, ∀ x, P.exterior x → (G.star (pull Y) x).card = (H.star Y (v x)).card) :
    Transfers G P H R S v d pull := by
  intro J K r p O U Y M A B L₀ Z L η g κ δ θ ε ν paint e allowed late
  refine ⟨fun _ => sub _,left M,fun c => one (e.matchings c),fun _ _ ne => dis (e.separate ne),
    ?_,?_,e.proper,e.light,e.waiting⟩
  · intro x hx c
    rw [← card_pos,star (M c) (allowed c) x hx,card_pos]
    exact e.label (v x) (live x hx) c
  · intro x hx none
    rw [star _ sdiff_subset x hx]
    exact late (v x) (live x hx) none

end Transfer

variable {J : Type} [Fintype V] [DecidableEq V] (C : Grouping P J) (G : Graph V E)
    [DecidableRel G.underlying.Adj] {N d : ℕ} (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType]

set_option maxHeartbeats 650000 in
theorem early (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) :
    Transfers G P (expanded C G Q) (reserved C G Q univ) (live C G N d)
      (orig C G N d) d (names C G Q) :=
  transfers G P _ _ _ _ _ _ (names_sub C G Q) (names_left C G Q)
    (names_matching C G Q) (names_disjoint C G Q) (exterior_live C G N d)
    (exterior_star C G Q pads)

end
end MultiTotal.Placement
