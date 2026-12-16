import MultiDivision.Host
import MultiDivision.Joint
import MultiDivision.OrdinaryOther

/-! Obtain the ordinary parity estimates and exterior exclusions
for a single painting, at all target parts simultaneously. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect Bits TotalColoring.Extraction Stage
open TotalColoring.Reserve Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def ParityColors (c : Cutoffs N n) (p r : ℕ) (ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
    (f : ↥(Z.exterior G D) → Fin r ⊕ Fin p),
    (∀ x, ¬A.hit (f x) x.val) ∧
    (∀ x y, (constraint G.underlying D (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)).Adj x.val y.val → f x ≠ f y) ∧
    X.Exclusions c ν f ∧
    ∀ i, P.opposite i = i → P.part i ∈ Z.targets G D X.A →
      let T := Ordinary.columns (P.part i).card (A.coverage (P.part i))
      T.card ≤ 2*(P.part i).card ∧
      (X.smallPart c i → Visible G P D i → c.θ/100000*p/2 ≤ (T.card:ℝ))

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t ε L κ ν δ : ℝ}

set_option maxHeartbeats 4200000 in
theorem SplitHost.parity (input : X.SplitHost c p j r h m t (3*Selection.rate N n) ε L κ ν δ)
    (concl : X.Conclusions c (weightThreshold σ)) (reg : ∀ x, G.deg x = D)
    (thin : 3*Selection.rate N n ≤ 100*σ) (pal : r+p=D+2)
    (large : Stage.Large p D N m j c.θ (3*Selection.rate N n) t β)
    (tiny : 6*(3*Selection.rate N n) ≤ c.θ/100000*(4*share j)) (four : 4 ≤ D) :
    X.ParityColors c p r ν := by
  obtain ⟨B,_,_,_,_,_,split⟩ := input
  have out := (X.exterior_contacts c thin).2
  obtain ⟨Z,paint,J',inst,U,_,_,C,T,fin,inst',loc,sep,K,_,_,_,go⟩ :=
    split.parity out (X.small_bounds c concl reg) large pal tiny
  let F : PairedParts (V ⊕ Σ i, C i) := ⟨∅,by simp,id,by simp,by simp⟩
  obtain ⟨M,A,f,_,_,joined,parity⟩ := go F (by simp [F,PairedParts.blocks])
  refine ⟨A,f,joined.free,joined.labels.proper,X.exclusions c concl thin f joined.labels,?_⟩
  intro i fixed target
  have bounds := parity i fixed
  refine ⟨bounds.1 ?_,bounds.2⟩
  by_cases sm : X.smallPart c i
  · exact Or.inl sm
  right
  rw [pal]
  exact (X.ordinary_other c concl four fixed target (fun pick => sm pick.1)).1

end
end MultiTotal.Graph.Extraction
