import MultiEarly.Estimates
import MultiEarly.Ordinary
import MultiEarly.Changes

/-! Add the costs of both rounds to the balanced boundary
and discrepancy counts, using the same switches throughout. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I C J Z : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n : ℕ} {u γ η τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ}
    [Fintype Z] [Fintype J] {P : Layout V E I J}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {θ δ ε ν ρ g κ : ℝ} {e : V → Option I}
    {W : Finset (Finset V)} {h : X.Screen}

def Completed (G : Graph V E) (R : Finset E) (U : C → Finset E)
    (A B : I → Finset V) (P : Layout V E I J) (S : Finset V)
    (H : SimpleGraph Z) [DecidableRel H.Adj] (O : Finset Z) (L : Finset (Finset Z))
    (j : Z ↪ V) (d : ℕ) (η g κ δ θ ε ν : ℝ) : Prop :=
  ∃ (Y Y' : C → Finset E) (paint : V → Option C),
    Early G R U A B P S H O L j d η g κ δ θ ε ν Y Y' paint ∧
    (∀ c, G.Matching (Y c)) ∧ (Pairwise fun i j => Disjoint (Y i) (Y j)) ∧
    (∀ c, Y c ⊆ U c ∪ R) ∧
    ∀ v, ((univ.filter fun c => G.star (Y c) v ≠ G.star (U c) v ∨
      G.star (Y' c) v ≠ G.star (Y c) v).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8)

omit [Fintype Z] [Fintype J] in
set_option maxHeartbeats 2400000 in
theorem Recolored.early
    (done : Shortcut.Recolored G R U S A B e u ρ g κ ν W n h H O L j P.part θ δ ε)
    (init : Initial G U A B P d γ η) (dp : 0 < d)
    (rd : Fintype.card C ≤ d) (avoid : ∀ c, Disjoint (U c) R)
    (watch : ∀ i, ∃ Z ∈ W, P.part i ⊆ Z) (sc : ChangesScale m d γ) :
    Shortcut.Completed G R U A B P S H O L j d η g κ δ θ ε ν := by
  obtain ⟨tab,x,Y,law,pos,safe,swaps,first,parity,sets,sites,dis,ind,prior,avg,
    M,K,usedEq,ins,pack,counts,terminal,Y',paint,final,misses⟩ := done
  have act := touched swaps sets sites counts final watch sc.length sc.logs avoid
  have change := changes swaps sets sites counts final watch sc.length sc.logs avoid
  have bound (i : I) (pair : (B i).Nonempty) : 1 ≤ (⌈width (A i) (B i)/d⌉₊ : ℝ) := by
    have pos : 0 < width (A i) (B i) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr pair)) (le_max_right _ _)
    exact Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (div_pos pos (Nat.cast_pos.mpr dp)))
  have sign (i) (pair : (B i).Nonempty) :=
    signed_bounds (init.individual i pair) (init.total i pair) (init.balance i pair)
      (swaps.perColor i pair) (swaps.total i pair)
      (final.individual i pair) (final.total i pair) (bound i pair)
  refine ⟨Y,Y',paint,?_,swaps.matchings,swaps.separate,swaps.allowed,?_⟩
  · exact ⟨final.matchings,final.separate,final.allowed,final.unique,final.label,
      final.live,final.proper,final.light,final.waiting,
      fun i ord => ordinary_count first parity counts final.parity i ord (init.parity i ord),
      fun i pair => (sign i pair).1,fun i pair => (sign i pair).2.1,fun i pair => (sign i pair).2.2,
      fun k => boundary_each G _ _ (change.2.1 k) (init.each k),
      fun k un => boundary_total G _ _ (change.2.1 k) rd sc.sum (init.all k un),
      change.1,act.2.2⟩
  · intro v
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (act.1 v)
    intro c hc
    obtain ⟨mem,hit⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem,?_⟩
    by_contra! away
    exact hit.elim (fun ne => ne (swaps.outside c v away.1)) (fun ne => ne (final.outside c v away.2))

end
end MultiTotal.Shortcut
