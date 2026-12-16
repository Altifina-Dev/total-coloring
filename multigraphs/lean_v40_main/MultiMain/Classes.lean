import MultiMain.Install
import MultiMain.Input
import MultiMain.Named

/-! The projected matchings use either genuine surviving names or
fresh virtual pairs in the prescribed blocks. The forbidden set
contains the final reserve and all the protected names. -/

namespace MultiTotal.Stage

open Finset Graph Factor Protect TotalColoring.Reserve TotalColoring.Restore
open TotalColoring.Split TotalColoring.Stages TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E I K B : Type} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [de : DecidableEq E] {G : Graph V E} {layout : PadLayout G B}
    {D W R F : Finset E} {H Y : Finset V} {S : K → Finset V}
    {f : V → ℕ} {A : ↥H → Finset E} {T : Finset (Finset V)}
    {U : I → Finset E} {L Z : I → Finset V} {a : I → ℝ}
    {d N j p h k u r s : ℕ} [NeZero d] {θ η β : ℝ}

def Classes (G : Graph V E) (C forbidden : Finset E) (T : Finset (Finset V))
    (L Z : I → Finset V) (a : I → ℝ) (q : V → ℕ) (d N r : ℕ) (γ : ℝ) : Prop :=
  Disjoint C forbidden ∧
  ∃ (T' : Finset (Finset V)) (n : ℕ) (M : Fin r → SimpleGraph V) (b w : V → ℕ),
    T ⊆ T' ∧ (∀ x : V, {x} ∈ T') ∧ 0 < n ∧ n ≤ 2*ticks d+1 ∧
    FirstOutput (G.spanning C) (G.view univ) T' L Z a M b w d N n γ ∧
    (∀ x, w x ≤ q x) ∧
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
      (∀ x y, J.Adj x y → NewPair (G.view univ) L Z x y) ∧
      (∀ x, (J.degree x : ℝ) ≤ n * (3 * err d)) ∧
      ∃ M' : Fin r → Finset (↥C ⊕ J.edgeSet),
        (∀ i, ((G.spanning C).overlay (simpleNames J)).Matching (M' i)) ∧
        (Pairwise fun i j => Disjoint (M' i) (M' j)) ∧
        (∀ i, ((G.spanning C).overlay (simpleNames J)).view (M' i) = M i) ∧
        (∀ x, Round.missed ((G.spanning C).overlay (simpleNames J)) M' x = requests M x)

theorem early_classes (sch : Schedule d N j (p+3) θ (4*share u) β)
    (deg : Degrees d u k h) (late : 4*share u*d ≤ s) (split : r + s = d + 2)
    (m : Restoration layout W R F H Y S f d N h (θ*(4*share u)) η β A)
    (hd : 2 ≤ d) (bound : ∀ x, G.deg x ≤ d+1)
    (original : ∀ x, (G.star (univ \ D) x).card ≤ 1) (info : Input G D T U L Z a d N p) :
    Classes G (surviving W F A m.removed) ((R \ Protect.incoming H A) ∪ F)
      T L Z a m.q d N r (4*share u) := by
  have eqE : de = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst de
  obtain ⟨T',sub,t,g⟩ := info.compile hd (lt_of_lt_of_le (by decide : 0 < 2) sch.np)
  obtain ⟨n,M,b,w,pos,num,out,paid⟩ := install sch deg late split m bound original t g
  exact ⟨m.disjoint,T',n,M,b,w,sub,t.singles,pos,num,out,paid,
    realize out.thin out.pairs out.load⟩

end
end MultiTotal.Stage
