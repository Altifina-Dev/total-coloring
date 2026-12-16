import MultiPick.Theorem
import MultiEarly.Conclusion
import MultiHolder.Scale

/-! Obtain all conclusions for one family of named matchings.
The holder schedule, the path selection and both switches use
the same exterior graph and palette. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J Z : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {r : ℕ} {U : Fin r → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n N μ : ℕ} {u γ η τ₁ τ z l w b : ℝ} {X : System (Fin r) S m (τ₁/d) τ}
    [Fintype Z] [Fintype J] {P : Layout V E I J}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {θ δ ν ρ g κ : ℝ} {e : V → Option I}
    {W : Finset (Finset V)} {h : X.Screen}

structure Sites (G : Graph V E) (R : Finset E) (A B : I → Finset V)
    (P : Layout V E I J) (W : Finset (Finset V)) (d N : ℕ) : Prop where
  upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d
  degree : ∀ x, (G.star R x).card ≤ d
  size : ∀ i, ((P.part i).card : ℝ) ≤ 4002*(N:ℝ)*d
  dis : Pairwise fun i j => Disjoint (P.part i) (P.part j)
  avoid : AvoidTests G A B W
  watch : ∀ i, ∃ Z ∈ W, P.part i ⊆ Z

set_option maxHeartbeats 3200000 in
theorem PathEstimates.finish
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (sites : Sites G R A B P W d N)
    (link : X.Multilink H O L j w θ (Stage.menuMiss d))
    (schedule : Holder.Prices d w θ ν τ₁)
    (price : Walk.Price N d m (Holder.duration w) (γ/μ) θ z ν (δ/μ) τ τ₁
      ((w^2)^2) (Graph.gain w))
    (np : 1 ≤ N) (pal : (1-Graph.gain w/4)*d ≤ r) (rd : r ≤ d)
    (absent : ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d)
    (mean : 2 * (100*w) ≤ ν / 4)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (near : h.near = First.Contacts.near H d θ O L j)
    (move : Shortcut.Transfers G R U S A B e u ρ g κ ν W (First.Contacts.light H d θ O L j) n h)
    (init : Initial G U A B P d γ η) (sc : ChangesScale m d γ) :
    Shortcut.Completed G R U A B P S H O L j d η g κ δ θ ((w^2)^2) ν := by
  obtain ⟨T,eq,eg,steps,last,tail⟩ := schedule.schedule link pal rd
  have high : Fintype.card (Fin r) ≤ d := by rwa [Fintype.card_fin]
  rw [← eq]
  refine Recolored.early (spec.recolor p total small sites.upper sites.degree P.part link T
    (by rw [eq,eg]; exact price) np high sites.size sites.dis absent steps last mean tail inputs
    tiny room sites.avoid near move) init (Nat.cast_pos.mp p.dp) high spec.avoid sites.watch sc

end
end MultiTotal.Shortcut
