import MultiSelected.Pay
import MultiSelected.Picked

/-! Apply the simultaneous selection to exactly the transfers
and the path system of Theorem 5.4. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    (spec : PathEstimates G U R F A B S u z γ d X)
    (p : ReserveData G R D A B S d N γ η u t l) (small : 4*η ≤ 0.49*z)

variable {J : Type} [Fintype J] (part : J → Finset V)


variable {Z : Type} [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj]
    {O : Finset Z} {L : Finset (Finset Z)} {j : Z ↪ V} {w θ b₀ δ : ℝ} {a : ℕ}
    (link : X.Multilink H O L j w θ b₀) (T : (X.multiMenu link).Parameters a)

open TotalColoring.Selection

open TotalColoring.Extraction
variable {ν : ℝ} (price : Price N d m a γ θ z ν δ τ τ₁ T.epsilon T.gamma)


variable {b ρ g κ : ℝ} {e : V → Option I} {W : Finset (Finset V)} {n : ℕ} {h : X.Screen}

include spec p small price in
set_option maxHeartbeats 3200000 in
theorem PathEstimates.select
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (absent : ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d)
    (steps : (X.multiProcess link T).SmallSteps)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : X.MultiContactReady link T ν)
    (inputs : PathInputs G U R A B S u η d b) (checks : AvoidTests G A B W)
    (near : h.near = First.Contacts.near H d θ O L j)
    (move : Walk.Transfers G R F U S A B e u ρ g κ ν W (First.Contacts.light H d θ O L j) n h) :
    Picked G R F U S A B e u ρ g κ ν W n h H O L j part θ δ T.epsilon := by
  obtain ⟨tab,x,Y,law,pos,safe,swaps,sets,sites,dis,ind,prior,avg⟩ := move
  let M : System.Transfers V C := ⟨X.multi_protectEnds link (ends S x),used x,
    insertPairs G R F u (short A B (remain (actual G R u))) x⟩
  have loss (v) (hv : v ∈ S) (out : ∀ c, v ∉ ends S x c) :
      X.multi_transferMass link T M v ≤ Fintype.card C * τ + T.epsilon / 400 * d :=
    X.multi_guard_transfer link T M h near x rfl avg v hv out
      (spec.avoid_chosen p inputs checks link M price.avoid rd law x pos safe swaps sets sites
        rfl rfl v hv)
  obtain ⟨K,run⟩ := spec.run p small part link T price M (ends S x) np rd size few absent
    steps endtime mean contact loss
  have sep := run.separated h near rfl dis ind
  obtain ⟨_,_,_,tiny⟩ := link.contacts.light_bounds j S (by have := link.big; omega) link.ht
  refine ⟨tab,x,Y,law,pos,safe,swaps,sets,sites,dis,ind,prior,avg,M,K,rfl,rfl,run.1,
    run.counts,?_,fun _ hv => sep.painted hv,fun _ _ adj => sep.proper adj,
    run.light tiny prior,run.test_waiting⟩
  obtain ⟨_,_,_,keep,rfl,_,_,_,terminal,_⟩ := run
  exact spec.terminals p small terminal

end
end MultiTotal.Walk
