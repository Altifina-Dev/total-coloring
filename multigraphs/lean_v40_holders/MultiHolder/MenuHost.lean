import MultiHolder.Menu
import MultiTransfer.Extracted
import TotalColoring.KernelLink

/-! Exterior neighbors of an exterior vertex remain neighbors on the
padded host, including when there are parallel names. The neighborhood
test from the returned matchings bounds the misses used by the menu. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

def menuMiss (d : ℕ) := 2 * (2 * 10^8 * (d:ℝ)^((1:ℝ)/3))

structure MenuSize (d : ℕ) (w : ℝ) : Prop where
  big : 5 ≤ d
  large : 4 ≤ w^2*d
  loss : 2 * menuMiss d * d ≤ w^2*d^2/4 - w^2*d^2/10

/-- At w/2 the v66 estimate has a quarter of the allowed pair loss.
Four times its old coefficient dominates the new miss allowance. -/
theorem menu_size (w : ℝ) (wp : 0 < w) : ∃ D : ℕ, ∀ d ≥ D, MenuSize d w := by
  obtain ⟨D,scale⟩ := TotalColoring.Host.Parts.link_scale (w/2) (by positivity)
  refine ⟨D,fun d hd => ?_⟩
  obtain ⟨big,large,loss⟩ := scale d hd
  refine ⟨big,by linarith only [large],?_⟩
  unfold menuMiss
  linarith only [loss, show 0 ≤ (d:ℝ)^((1:ℝ)/3)*d by positivity]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k m : ℕ} (Q : G.PadGraphs P N d)
    {γ η t L θ ε z cap τ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

theorem exterior_neighbor {x y : V} (hx : P.exterior x) (edge : G.underlying.Adj x y) :
    ((H).view univ).Adj (.inl x) (.inl y) := by
  obtain ⟨ne,e,ax,ay⟩ := edge
  have he : e ∈ G.star (G.keptEdges P) x := by
    rw [G.kept_exterior P hx]
    exact G.mem_star.mpr ⟨mem_univ _,ax⟩
  refine ⟨G.keptName P Q ⟨e,(G.mem_star.mp he).1⟩,mem_univ _,?_⟩
  have joins : G.Joins e x y := by
    unfold Graph.Inc at ax ay
    unfold Graph.Joins
    grind
  rcases joins with a | b
  · exact .inl ⟨congrArg Sum.inl a.1, congrArg Sum.inl a.2⟩
  · exact .inr ⟨congrArg Sum.inl b.1, congrArg Sum.inl b.2⟩

variable {G P Q} [DecidableRel G.underlying.Adj]
    {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {O : Finset V} {W : Finset (Finset V)} {w scale : ℝ}
    {U : Fin r → Finset (G.padHost P Q).EdgeType}
    {D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ}

local notation "Y" => assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
local notation "U₀" => fun i => narrow (H) (X) (U i)
local notation "J" => original G P N d

variable (c : Common G P Q A B S R R' F θ η γ t ε j k r)
include c

theorem Common.menu_balance
    (ok : Joint G P Q (X) A B S (Y) (G.liftNames P Q F) R' r h k γ η L U)
    (spec : PathEstimates (H₀) (U₀) (narrow (H) (X) R')
      (narrow (H) (X) (G.liftNames P Q F)) A B S k z γ d D)
    (away : ∀ x ∈ O, P.exterior x) (x : V) (hx : x ∈ O) (i : Fin r) :
    (((O.filter fun y => G.underlying.Adj x y ∧ ¬D.good i ((J) y)).card) : ℝ) ≤
      menuMiss d := by
  let Z := O.filter fun y => G.underlying.Adj x y ∧ ¬D.good i ((J) y)
  have sub : Z.map (J) ⊆ Walk.misses (H₀) (U₀) S i ∩
      visitClip (X) (((H).view univ).neighborFinset (.inl x)) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    obtain ⟨inside,edge,miss⟩ := mem_filter.mp hy
    refine mem_inter.mpr ⟨mem_filter.mpr
      ⟨original_exterior G P N d c.setting.live_eq y (away y inside),?_⟩,?_⟩
    · rw [(spec.names.2.2 i).2.2.2] at miss
      exact fun hit => miss (fun _ => hit)
    · exact mem_visitClip.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr
        (exterior_neighbor G P Q (away x hx) edge))
  have card := card_le_card sub
  rw [card_map] at card
  exact (Nat.cast_le.mpr card).trans
    (ok.visit_starts c.setting.live_eq i _ (visit_neighbors G P Q (.inl x)))

theorem Common.multilink
    (ok : Joint G P Q (X) A B S (Y) (G.liftNames P Q F) R' r h k γ η L U)
    (spec : PathEstimates (H₀) (U₀) (narrow (H) (X) R')
      (narrow (H) (X) (G.liftNames P Q F)) A B S k z γ d D)
    (contacts : First.Contacts G.underlying d w O W)
    (away : ∀ x ∈ O, P.exterior x) (size : MenuSize d w) (ht : 0 < scale)
    (pos : 0 ≤ w) (tiny : 100*w ≤ scale^3/100) (beta : w^2 ≤ scale)
    (small : w^2 ≤ 1) (row : τ + 5*cap ≤ 1/2) :
    D.Multilink G.underlying O W (J) w scale (menuMiss d) := by
  have nn := D.cap
  rw [le_div_iff₀ c.setting.scale.dp, zero_mul] at nn
  exact ⟨contacts,fun x hx => original_exterior G P N d c.setting.live_eq x (away x hx),
    size.big,ht,pos,tiny,beta,small,size.large,nn,row,size.loss,c.menu_balance ok spec away⟩

end
end MultiTotal.Stage
