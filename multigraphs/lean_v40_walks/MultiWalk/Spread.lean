import MultiWalk.Missed
import MultiWalk.Test
import MultiWalk.OneStep
import MultiBalance.Combined

/-! Step 1 of Theorem 5.4. The balanced early matchings may be
chosen with the two energy estimates for every set of ordinary
starts and the uniform bound on starts in each exceptional class. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h : ℕ} (Q : G.PadGraphs P N d)
    {γ η l : ℝ} {F R : Finset (G.padHost P Q).EdgeType}

def classes (N d : ℕ) (E₀ : G.PadVertex P N d → Option K) (i : K) :=
  (live G P N d).filter fun x => E₀ x = some i

def SpreadEarly (F R : Finset (G.padHost P Q).EdgeType)
    (Q₀ : Matrix (G.PadVertex P N d) (G.PadVertex P N d) ℝ)
    (E₀ : G.PadVertex P N d → Option K) (r h : ℕ) (γ η l : ℝ) : Prop :=
  let B := G.padHost P Q
  let W := (univ : Finset B.EdgeType).filter fun e => e.isRight
  ∃ (C : Finset B.EdgeType) (J : SimpleGraph (G.PadVertex P N d)) (_ : DecidableRel J.Adj),
    Disjoint C (R ∪ F) ∧
    (∀ x y, J.Adj x y → NewPair (B.view univ) (side G P N d true) (side G P N d false) x y) ∧
    (∀ x, (J.degree x : ℝ) ≤ allowance d) ∧
    ∃ U : Fin r → Finset (↥C ⊕ J.edgeSet),
      let H := onHost G P Q C J
      (∀ j, H.Matching (U j)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ x, (∑ j, ((H.star (U j ∩ virtualUse C W J) x).card : ℝ)) ≤
        (B.star W x).card - ((B.star (R ∩ W) x).card : ℝ) + allowance d) ∧
      (∀ x, (Round.missed H U x : ℝ) ≤ allowance d) ∧
      (∀ k, (∑ x ∈ classes G P N d E₀ k, (Round.missed H U x : ℝ)) ≤ 9 * (classes G P N d E₀ k).card + allowance d) ∧
      Totals G P Q (Round.missed H U) γ η ∧ Counts G P Q C J U γ η ∧
      ∃ A : (stripped G P Q C J U).Painting (Fin r),
        Recolored G P Q C J U A (importance Q₀ E₀ d h γ l) η ∧
        ∀ j, Energy Q₀ ((live G P N d).filter fun x => ¬ A.hit j x ∧ E₀ x = none)
          h d (10^8) γ l ∧
          ∀ i, (((live G P N d).filter fun x => ¬ A.hit j x ∧ E₀ x = some i).card : ℝ)
            ≤ 2 * 10^8

def Returns {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (Q₀ : Matrix W W ℝ)
    (E₀ : W → Option K) (h d : ℕ) (l : ℝ) : Prop :=
  ∀ x ∈ S, E₀ x = none → (Q₀ ^ (2*h)) x x ≤ 1 / (l * d)

omit [Fintype K] in
theorem spread_early (Q₀ : Matrix (G.PadVertex P N d) (G.PadVertex P N d) ℝ)
    (E₀ : G.PadVertex P N d → Option K) (q : Kernel Q₀)
    (dp : 0 < d) (gp : 0 < γ) (gl : γ ≤ 1) (lp : 0 < l) (hp : 0 < h)
    (cap : ∀ i j, Q₀ i j ≤ 100 / (γ * d))
    (ret : Returns (live G P N d) Q₀ E₀ h d l)
    {u : ℝ} (big : 10 * (1+l) * (20 + 30/γ) / γ ≤ N) (enough : γ*d/5 ≤ u)
    (mult : (G.padHost P Q).mu ≤ 2)
    (jump : ∀ x y, y ∈ live G P N d → Q₀ x y = actual (G.padHost P Q) R u x y)
    (small : ∀ i, 9 * ((classes G P N d E₀ i).card : ℝ) + allowance d ≤ d)
    (early : BalancedEarly G P Q F R (classes G P N d E₀) r γ η) :
    SpreadEarly G P Q F R Q₀ E₀ r h γ η l := by
  obtain ⟨C,J,dec,avoid,safe,deg,U,thin,dis,virt,pt,exc,tot,counts,choose⟩ := early
  have up : 0 < u := lt_of_lt_of_le (by positivity) enough
  have one := one_step G P Q R up.le mult tot jump
  have scale := one_step_scale gp gl lp.le (Nat.cast_pos.mpr dp) big enough
  have test := balance_test q (Round.missed (onHost G P Q C J) U) dp gp lp hp
    cap ret (by positivity) scale one (fun i => (exc i).trans (small i))
  obtain ⟨A,ok⟩ := choose _ test
  refine ⟨C,J,dec,avoid,safe,deg,U,thin,dis,virt,pt,exc,tot,counts,A,ok,?_⟩
  intro j
  refine ⟨missed_energy q dp gp lp ok.spread j _ ?_ ?_, missed_count q gp lp ok.spread j⟩
  · intro x hx
    obtain ⟨mem,miss,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,miss⟩
  · intro x hx
    exact (mem_filter.mp hx).2.2

end
end MultiTotal.Stage
