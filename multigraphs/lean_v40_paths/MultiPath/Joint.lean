import MultiPath.System
import MultiStep.Host

/-! The matching tests, route allocations and stopped paths use the
same named recoloring. Keep the original witnesses for all the tests
in the existential conclusion. -/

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

def Joint (X : Finset (G.PadVertex P N d)) (A B : K → Finset (↥X))
    (S : Finset (↥X)) (e : (↥X) → Option K) (F R : Finset (H).EdgeType)
    (r h : ℕ) (u γ η L : ℝ) (T : Fin r → Finset (H).EdgeType) : Prop :=
  let H₁ := induced (H) X
  let R₁ := narrow (H) X R
  let q := liftKernel (put X) (Walk.step A B (actual H₁ R₁ u))
  let J₀ := G.padHost P Q
  let W := (univ : Finset J₀.EdgeType).filter fun z => z.isRight
  ∃ (C : Finset J₀.EdgeType) (J : SimpleGraph (G.PadVertex P N d)) (_ : DecidableRel J.Adj),
    Disjoint C (R ∪ F) ∧
    (∀ x y, J.Adj x y → NewPair (J₀.view univ) (side G P N d true) (side G P N d false) x y) ∧
    (∀ x, (J.degree x : ℝ) ≤ allowance d) ∧
    ∃ U : Fin r → Finset (↥C ⊕ J.edgeSet),
      let H₂ := onHost G P Q C J
      (∀ j, H₂.Matching (U j)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ x, (∑ j, ((H₂.star (U j ∩ virtualUse C W J) x).card : ℝ)) ≤
        (J₀.star W x).card - ((J₀.star (R ∩ W) x).card : ℝ) + allowance d) ∧
      (∀ x, (Round.missed H₂ U x : ℝ) ≤ allowance d) ∧
      (∀ k, (∑ x ∈ classes G P N d (liftClass (put X) e) k, (Round.missed H₂ U x : ℝ)) ≤ 9 * (classes G P N d (liftClass (put X) e) k).card + allowance d) ∧
      Totals G P Q (Round.missed H₂ U) γ η ∧ Counts G P Q C J U γ η ∧
      ∃ a : (stripped G P Q C J U).Painting (Fin r),
        Recolored G P Q C J U a (importance q (liftClass (put X) e) d h γ L) η ∧
        Returned G P Q C J U a R F T ∧ ExactNames G P Q C J U a T ∧
        ∀ j, (∀ i, ((S.filter fun x =>
          ¬ (H₁.star (narrow (H) X (T j)) x).Nonempty ∧ e x = some i).card : ℝ) ≤ 2 * 10^8) ∧
        Walk.Routed H₁ R₁ (narrow (H) X F) (narrow (H) X (T j)) S A B u
          (starts H₁ (narrow (H) X (T j)) S e) γ L (10^8) h d

set_option maxHeartbeats 2500000 in
theorem joint_routes {θ f : ℝ} (p : ReserveData (H₀) (R₀) D A B S d N γ η u t l)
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
    ∃ T : Fin r → Finset (H).EdgeType,
      Joint G P Q X A B S e F R r h u γ η L T ∧
      PathInputs (H₀) (fun j => narrow (H) X (T j)) (R₀) A B S u η d
        (2*10^8*(d:ℝ)^((1:ℝ)/3)) := by
  obtain ⟨C,J,dec,avoid,safe,deg,U,matchU,dis,virt,miss,cl,tot,cnt,a,ok,tests⟩ := given
  obtain ⟨T,back,names⟩ := ok.back_exact safe avoid
  have sub (j) : T j ⊆ (H).inside X := by
    intro z hz
    obtain ⟨x,y⟩ := back.keep j z hz
    simp only [Graph.inside, mem_filter, mem_univ, true_and]
    exact ⟨keep _ x, keep _ y⟩
  have occ (j) (k : K) :
      Occupied (H) (T j) ((A k).map (put X)) ((B k).map (put X)) η d := by
    obtain ⟨i,hi,ha,hb⟩ := sides k
    rw [ha,hb]
    exact back.occupied_geometry ok pads safe (Nat.cast_pos.mp p.scale.dp) half big geom i hi j
  refine ⟨T,⟨C,J,dec,avoid,safe,deg,U,matchU,dis,virt,miss,cl,tot,cnt,a,ok,back,names,?_⟩,
    fun j => narrow_matching (H) X (back.matching j),
    fun j k => narrow_occupied (H) X (sub j) (occ j k),
    fun j => narrow_few (H) X (sub j) ss (back.few_actual R u j)⟩
  intro j
  constructor
  · intro i
    have eq := start_map (H) X (e := e) (sub j) ss (a.hit j) (back.hit j) (some i)
    have hcard := (tests j).2 i
    rw [← eq, card_map] at hcard
    exact hcard
  · convert narrow_route (H) X (A := A) (B := B) (t := t) (N := N) (D := D) (η := η)
      (b := 2*10^8*(d:ℝ)^((1:ℝ)/3)) (l := l) (e := e) (g := 10^8)
      (by convert p using 1) (sub j) ss (back.matching j) (occ j) (by positivity)
      (back.few_actual R u j) fn fee lp (by positivity) hp loss (a.hit j) (back.hit j)
      (tests j).1 using 1

end
end MultiTotal.Stage
