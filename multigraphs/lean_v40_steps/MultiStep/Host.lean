import MultiStep.NarrowRoute
import MultiStep.BackPair
import MultiStep.Exact
import MultiStep.Spread

/-! On one recoloring obtain all the nonexceptional starting
distributions, with the original protected names excluded. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L : ℝ} {F R : Finset (G.padHost P Q).EdgeType}
    {X : Finset (G.PadVertex P N d)} {A B : K → Finset (↥X)} {S : Finset (↥X)}
    {D : (↥X) → ℝ} {e : (↥X) → Option K}

local notation "H" => G.padHost P Q
local notation "H₀" => induced (H) X
local notation "R₀" => narrow (H) X R
local notation "Q₀" => Walk.step A B (actual (H₀) (R₀) u)
local notation "Q₁" => liftKernel (put X) (Q₀)
local notation "E₁" => liftClass (put X) e

def EarlyRoutes (X : Finset (G.PadVertex P N d)) (A B : K → Finset (↥X))
    (S : Finset (↥X)) (e : (↥X) → Option K) (F R : Finset (H).EdgeType)
    (r h : ℕ) (u γ η L : ℝ) : Prop :=
  let H₁ := induced (H) X
  let R₁ := narrow (H) X R
  let q := liftKernel (put X) (Walk.step A B (actual H₁ R₁ u))
  ∃ (C : Finset (H).EdgeType) (J : SimpleGraph (G.PadVertex P N d)) (_ : DecidableRel J.Adj)
    (U : Fin r → Finset (↥C ⊕ J.edgeSet))
    (a : (stripped G P Q C J U).Painting (Fin r)) (T : Fin r → Finset (H).EdgeType),
    Recolored G P Q C J U a (importance q (liftClass (put X) e) d h γ L) η ∧
    Returned G P Q C J U a R F T ∧ ExactNames G P Q C J U a T ∧
    ∀ j, (∀ i, ((S.filter fun x =>
      ¬ (H₁.star (narrow (H) X (T j)) x).Nonempty ∧ e x = some i).card : ℝ) ≤ 2 * 10^8) ∧
    Routed H₁ R₁ (narrow (H) X F) (narrow (H) X (T j)) S A B u
      (starts H₁ (narrow (H) X (T j)) S e) γ L (10^8) h d

set_option maxHeartbeats 1200000 in
theorem spread_routes {θ f : ℝ} (p : ReserveData (H₀) (R₀) D A B S d N γ η u t l)
    (keep : ∀ x, keepVertex G P x → x ∈ X)
    (ss : S.map (put X) = live G P N d)
    (sides : ∀ k, ∃ i, P.opposite i ≠ i ∧
      (A k).map (put X) = (P.part i).map Function.Embedding.inl ∧
      (B k).map (put X) = (P.part (P.opposite i)).map Function.Embedding.inl)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (geom : G.Geometry P N d θ η) (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (fn : 0 ≤ f) (fee : ∀ x, (((H).star F x).card : ℝ) ≤ f)
    (lp : 0 < L) (hp : 0 < h)
    (loss : SmallLoss d h γ L t l (2*10^8*(d:ℝ)^((1:ℝ)/3)) f u)
    (given : SpreadEarly G P Q F R (Q₁) (E₁) r h γ η L) :
    EarlyRoutes G P Q X A B S e F R r h u γ η L := by
  obtain ⟨C,J,dec,avoid,safe,_,U,_,_,_,_,_,_,_,a,ok,tests⟩ := given
  obtain ⟨T,back,names⟩ := ok.back_exact safe avoid
  refine ⟨C,J,dec,U,a,T,ok,back,names,?_⟩
  intro j
  have sub : T j ⊆ (H).inside X := by
    intro z hz
    obtain ⟨x,y⟩ := back.keep j z hz
    simp only [Graph.inside, mem_filter, mem_univ, true_and]
    exact ⟨keep _ x, keep _ y⟩
  constructor
  · intro i
    have eq := start_map (H) X (e := e) sub ss (a.hit j) (back.hit j) (some i)
    have hcard := (tests j).2 i
    rw [← eq, card_map] at hcard
    exact hcard
  · have occ (k : K) :
        Occupied (H) (T j) ((A k).map (put X)) ((B k).map (put X)) η d := by
      obtain ⟨i,hi,ha,hb⟩ := sides k
      rw [ha,hb]
      exact back.occupied_geometry ok pads safe (Nat.cast_pos.mp p.scale.dp) half big geom i hi j
    convert narrow_route (H) X (A := A) (B := B) (t := t) (N := N) (D := D) (η := η)
      (b := 2*10^8*(d:ℝ)^((1:ℝ)/3)) (l := l) (e := e) (g := 10^8)
      (by convert p using 1) sub ss (back.matching j) occ (by positivity)
      (back.few_actual R u j) fn fee lp (by positivity) hp loss (a.hit j) (back.hit j)
      (tests j).1 using 1

end
end MultiTotal.Stage
