import MultiMain.Classes
import MultiMain.MissCombined

/-! Initial numerical conclusions for the same named matchings.
Keep the unsimplified estimates for all the other tests and the
paired blocks so that more precise bounds can still be deduced. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Round TotalColoring.Stages TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {C F : Finset E} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {q l : V → ℕ}
    {d N r j p : ℕ} {θ γ β : ℝ}

def Controlled (G : Graph V E) (C F : Finset E) (T : Finset (Finset V))
    (L Z : I → Finset V) (a : I → ℝ) (q l : V → ℕ) (X : K → Finset V) (d N r : ℕ) (γ : ℝ) :=
  Disjoint C F ∧
  ∃ (T' : Finset (Finset V)) (n : ℕ) (M : Fin r → SimpleGraph V) (b w : V → ℕ),
    T ⊆ T' ∧ 0 < n ∧ n ≤ 2*ticks d+1 ∧
    FirstOutput (G.spanning C) (G.view univ) T' L Z a M b w d N n γ ∧
    (∀ x, w x ≤ q x + l x) ∧
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
      (∀ x y, J.Adj x y → NewPair (G.view univ) L Z x y) ∧
      (∀ x, (J.degree x : ℝ) ≤ allowance d) ∧
      ∃ U : Fin r → Finset (↥C ⊕ J.edgeSet),
        let H := (G.spanning C).overlay (simpleNames J)
        (∀ i, H.Matching (U i)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
        (∀ i, H.view (U i) = M i) ∧ (∀ x, Round.missed H U x = requests M x) ∧
        (∀ x, (Round.missed H U x : ℝ) ≤ allowance d) ∧
        (∀ k, (∑ x ∈ X k, (Round.missed H U x : ℝ)) ≤ 9 * (X k).card + allowance d)

theorem Classes.control (cols : Classes G C F T L Z a (fun x => q x + l x) d N r γ)
    (sch : Schedule d N j p θ γ β) (tp : 0 < θ) (gp : 0 < γ) (rd : r ≤ d)
    (cap : ∀ x, (q x : ℝ) ≤ 200 * ((Real.log d)^2 / (θ*γ))) (one : ∀ x, l x ≤ 1)
    (X : K → Finset V) (mem : ∀ k, X k ∈ T)
    (paid : ∀ k, ∑ x ∈ X k, (q x : ℝ) ≤ 6*(X k).card + err d) :
    Controlled G C F T L Z a q l X d N r γ := by
  obtain ⟨avoid,T',n,M,b,w,sub,singles,pos,steps,out,cost,J,dec,safe,deg,U,matchings,
    disjoint,view,miss⟩ := cols
  have sm := MissScale.of_room sch.room sch.plan.w.dp tp gp
  have ex := ExceptionalScale.of_room sch.room sch.plan.w.dp tp gp
  have hq (x) := (cost x).trans (Nat.add_le_add_left (one x) (q x))
  refine ⟨avoid,T',n,M,b,w,sub,pos,steps,out,cost,J,dec,safe,
    fun x => (deg x).trans (sm.degree steps),U,matchings,disjoint,view,miss,?_,?_⟩
  · intro x
    rw [miss x]
    exact (out.pointwise_combined sm gp sch.np rd steps singles hq cap x).1
  · intro k
    simp only [miss]
    exact out.exceptional_combined ex gp sch.gl sch.area rd steps hq (X k) (sub (mem k)) (paid k)

end
end MultiTotal.Stage
