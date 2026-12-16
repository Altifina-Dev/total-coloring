import MultiMain.SharpPrior
import MultiStages.LiftNames

/-! At a non-exterior vertex the nonoriginal names form a single
class. The other classes separate the marked and unmarked original
names. Their union is tested as the complement of the first class. -/

namespace MultiTotal

open Finset Factor TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

namespace PadClasses

variable {V E I : Type} [Fintype E] [Fintype I] {G : Graph V E} (C : PadClasses G I)
    {d : ℕ} {τ : ℝ}

theorem core_labels (hp : 0 < τ) (hd : 0 < d) (bound : ∀ x, G.deg x ≤ d) :
    ∃ lab : V → E → Label τ, C.Refines τ d lab ∧
      ∀ x, ¬ C.exterior x → ∀ e, lab x e = (false,some none) ↔ ¬ C.original e := by
  obtain ⟨old,ref⟩ := C.labels hp hd bound
  let lab (x : V) (e : E) : Label τ := if C.exterior x then old x e else
    (decide (C.marked x e),if C.original e then none else some none)
  refine ⟨lab,⟨?_,?_,?_⟩,?_⟩
  · intro x e f eq
    by_cases hx : C.exterior x
    · exact ref.mark x e f (by simpa only [lab,hx,ite_true] using eq)
    · have h := congrArg Prod.fst eq
      by_cases a : C.marked x e <;> by_cases b : C.marked x f <;>
        simp [lab,hx,a,b] at h ⊢
  · intro x hx e f eq
    have h := congrArg Prod.snd eq
    by_cases a : C.original e <;> by_cases b : C.original f <;>
      simp [lab,hx,a,b] at h ⊢
  · intro x hx i hi e he f
    simpa only [lab,hx,ite_true] using ref.exact_shore x hx i hi e he f
  · intro x hx e
    by_cases h : C.original e
    · simp [lab,hx,h]
    · have no : ¬ C.marked x e := by
        rintro ⟨i,_,_,he⟩
        exact h (C.mem_shore.mp he).2.1
      simp [lab,hx,h,no]

end PadClasses

theorem Factor.SharpCopy.complement {V E I : Type} [Fintype E] [DecidableEq I]
    {G : Graph V E} {R : Finset E} {lab : V → E → I} {j : ℕ}
    (s : SharpCopy G R lab j) (x : V) (p : E → Prop) [DecidablePred p] {q : I}
    (code : ∀ e, lab x e = q ↔ ¬ p e) :
    |(((G.star R x).filter p).card : ℝ) - share j * ((G.star univ x).filter p).card| ≤ 6 ∧
    |(((G.star R x).filter (fun e => ¬ p e)).card : ℝ) -
      share j * ((G.star univ x).filter (fun e => ¬ p e)).card| ≤ 6 := by
  constructor
  · simpa [classCount,flag,code] using s q x false
  · simpa [classCount,flag,code] using s q x true

namespace Graph

private theorem no_original_port {V X Y : Type} (peer : X → X)
    (inv : Function.Involutive peer) (fixed : ∀ x, peer x ≠ x) (x : V)
    (e : (portGraph V Y peer inv fixed).edgeSet) :
    ¬ (simpleNames (portGraph V Y peer inv fixed)).Inc (.inl x) e := by
  have no (v : V ⊕ X ⊕ Y) : ¬ (portGraph V Y peer inv fixed).Adj (.inl x) v := by
    rcases v with y | z | p <;> simp [portGraph]
  have adj := simpleNames_adj (portGraph V Y peer inv fixed) e
  rintro (eq | eq)
  · rw [eq] at adj
    exact no _ adj
  · rw [eq] at adj
    exact no _ adj.symm

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

omit [Fintype V] [Fintype I] in
theorem hostReal_complement (G : Graph V E) (P : Parts I V) {N d : ℕ}
    (Q : G.PadGraphs P N d) (x : V) (R : Finset (G.padHost P Q).EdgeType) :
    ((G.padHost P Q).star R (.inl x)).filter (fun e => ¬ G.hostReal P Q e) =
      ((G.padHost P Q).star R (.inl x)).filter (fun e => e.isRight) := by
  ext e
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro he
  rcases e with (e | e) | e
  · simp [hostReal]
  · exact (no_original_port (Y := G.PadExtra P N d) (G.padPeer P (d := d))
      (G.padPeer_involutive P) (G.padPeer_ne P) x e
      ((G.padHost P Q).mem_star.mp he).2).elim
  · simp [hostReal]

theorem hostReal_card (G : Graph V E) (P : Parts I V) {N d : ℕ} (Q : G.PadGraphs P N d)
    (x : V) :
    (((G.padHost P Q).star univ (.inl x)).filter (G.hostReal P Q)).card =
      (G.star (G.keptEdges P) x).card := by
  have eq : ((G.padHost P Q).star univ (.inl x)).filter (G.hostReal P Q) =
      (G.padHost P Q).star (G.liftNames P Q (G.keptEdges P)) (.inl x) := by
    ext e
    rw [mem_filter, mem_star, mem_star, G.mem_liftNames]
    rcases e with (e | e) | e
    · have hit : ∃ z : G.keptEdges P, z.val ∈ G.keptEdges P ∧
          G.keptName P Q z = .inl (.inl e) := ⟨e,e.property,rfl⟩
      simp only [hit,mem_univ,hostReal,true_and,and_true]
    · simp [hostReal,keptName]
      intro y hy he
      cases Sum.inl.inj he
    · simp [hostReal,keptName]
  rw [eq]
  exact G.liftNames_star P Q (Subset.refl _) x

theorem sharp_padded (τ : ℝ) (hp : 0 < τ) (j N : ℕ) (hj : 2 ≤ j) (np : 0 < N)
    (β : ℝ) (bp : 0 < β) (le : β ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
      (G : Graph V E) (P : Parts I V) (Q : G.PadGraphs P N d) (small : I → Prop),
      (∀ i, PadSpec N d (G.padDemand P N d i) (Q i)) →
      (∀ x, (G.padHost P Q).deg x = d) → (G.padHost P Q).mu ≤ 2 →
      (G.padHost P Q).HostGap d N β →
      ∃ lab, (G.hostClasses P Q small).Refines τ d lab ∧
        ∃ prior : Protect.Prior (G.padHost P Q) (G.padEmbed P N d) lab N d j β,
        ∀ i, ∀ x ∈ P.part i, ∀ b : Bool,
          |((((G.padHost P Q).star (prior.reserve b) (.inl x)).filter (G.hostReal P Q)).card : ℝ) -
            share j * (G.star (G.keptEdges P) x).card| ≤ 6 ∧
          |((((G.padHost P Q).star (prior.reserve b) (.inl x)).filter
            (fun e => ¬ G.hostReal P Q e)).card : ℝ) -
            share j * (((G.padHost P Q).star univ (.inl x)).filter
              (fun e => ¬ G.hostReal P Q e)).card| ≤ 6 := by
  obtain ⟨D,go⟩ := Protect.sharp_prior τ j N hj np β bp le
  refine ⟨max D 1,?_⟩
  intro d hd V E I _ _ _ G P Q small pads reg mu gap
  obtain ⟨large,dp⟩ := max_le_iff.mp hd
  obtain ⟨lab,ref,code⟩ := (G.hostClasses P Q small).core_labels hp dp (fun x => (reg x).le)
  obtain ⟨prior,sharp⟩ := go d large (G.padHost P Q) (G.padEmbed P N d) lab reg mu gap
    (G.padEmbed_sep P N d) (fun i => (pads i).order)
  refine ⟨lab,ref,prior,?_⟩
  intro i x hx b
  have here : ¬ (G.hostClasses P Q small).exterior (.inl x) := by
    rintro ⟨y,eq,ext⟩
    exact ext i (Sum.inl.inj eq ▸ hx)
  have both := (sharp b).complement (.inl x) (G.hostReal P Q) (code _ here)
  rw [G.hostReal_card P Q] at both
  exact both

end Graph
end
end MultiTotal
