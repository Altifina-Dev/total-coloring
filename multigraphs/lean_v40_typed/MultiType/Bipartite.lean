import MultiType.Side
import MultiType.Budget
import MultiType.Pair
import MultiType.PairUnused
import MultiType.ShortPairs

/-! The bipartite case at one remaining core. -/

namespace MultiTotal.Typed

open Finset Slots
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [DecidableEq C] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {R : Finset E}
    {N d t : ℕ} {a q b ρ : ℝ} {S : Finset V} {bad : V → Finset C}

private theorem side_input {P : (G.spanning R).Painting C} {X : C → ℕ}
    (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (side : Side P S bad N d a q)
    (inside : ∀ x ∈ S, ((S.filter (G.underlying.Adj x)).card:ℝ) ≤ a*d)
    (avoid : ∀ c ∈ trouble S bad d, X c = 0)
    (room : (t:ℝ) + ((∑ c, X c : ℕ):ℝ) + 0.15*d ≤ S.card) :
    PairInput G.underlying bad S X d t (cap N) N a := by
  refine ⟨side.row,inside,fun c hc => rare (fun h => hc.ne' (avoid c h)),?_,side.upper⟩
  have big : (1000:ℝ) ≤ d := by exact_mod_cast sz.big
  linarith only [room,big,mul_le_mul_of_nonneg_right sc.degree (Nat.cast_nonneg (α := ℝ) d)]

set_option maxHeartbeats 2500000 in
theorem bipartite (P : (G.spanning R).Painting C) (A B : Finset V) (apart : Disjoint A B)
    (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (card : Fintype.card C = d+2)
    (left : Side P A bad N d a q) (right : Side P B bad N d a q)
    (insideA : ∀ x ∈ A, ((A.filter (G.underlying.Adj x)).card:ℝ) ≤ a*d)
    (insideB : ∀ x ∈ B, ((B.filter (G.underlying.Adj x)).card:ℝ) ≤ a*d)
    (diff : |(A.card:ℝ)-B.card| ≤ 0.001*d)
    (gap : ρ/3*d^2 < ((G.gaps A B).card:ℝ))
    (signed : ∑ c, P.offset A B ((A.card:ℤ)-B.card) c = -2*((A.card:ℤ)-B.card))
    (point : ∀ c, (P.offset A B ((A.card:ℤ)-B.card) c).natAbs ≤ cap N)
    (mass : half (P.offset A B ((A.card:ℤ)-B.card)) ≤ 0.55*d + 0.01*max (A.card:ℝ) B.card) :
    ∃ f u : V → C, (∀ x ∈ A ∪ B, f x ∉ bad x) ∧
      (∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, G.underlying.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ A ∪ B, ¬P.hit (u x) x ∧ f x ≠ u x) ∧
      (∀ c, (A.filter fun x => c ∈ palette P f u x).card =
        (B.filter fun x => c ∈ palette P f u x).card) ∧
      ∀ S ∈ ({A,B} : Finset (Finset V)), ∀ c, (loss P S f u c:ℝ) ≤ q*d + limit N b := by
  let _ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 1000) sz.big
  obtain ⟨X,Y,t,sel⟩ := designate _ (trouble A bad d) (trouble B bad d) signed point
  obtain ⟨bound,cost⟩ := price sc sz sel (left.few dp sc.positive.le)
    (right.few dp sc.positive.le) left.upper right.upper
  have many : t*(A.card+B.card) < (G.gaps A B).card := by exact_mod_cast cost.trans_lt gap
  obtain ⟨l,r,nonedge⟩ := paired_pairs G A B apart many
  obtain ⟨fa,fb⟩ := fit sel left.lower right.lower diff mass bound sz.big
  obtain ⟨room,space,fill⟩ := placement sc sz bound card
  obtain ⟨f,W,u,v,labels⟩ := pair_labels G.underlying bad A B sel point
    (side_input sc sz left insideA sel.avoidA fa) (side_input sc sz right insideB sel.avoidB fb)
    apart l r nonedge card sc.positive.le room space fill
  have free (x) (hx : x ∈ A ∪ B) : ¬P.hit (f x) x := by
    intro hit
    apply labels.allowed x hx
    exact (mem_union.mp hx).elim (fun ha => left.covers x ha _ hit)
      (fun hb => right.covers x hb _ hit)
  have deg (x) (hx : x ∈ A ∪ B) : ((G.star R x).card:ℝ) ≤ a*d :=
    (mem_union.mp hx).elim (left.degree x) (right.degree x)
  obtain ⟨w,ok,same,count⟩ := pair_unused G P A B sel point labels apart free deg
    left.column right.column fa fb (sc.room sz).1
  refine ⟨f,w,labels.allowed,labels.proper,ok,same,fun S hS c =>
    (count S hS c).trans ?_⟩
  linarith only [(enough N b sz.bp sz.bs).2.2]

end
end MultiTotal.Typed
