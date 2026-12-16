import MultiSwitch.Exchange
import MultiSwitch.Result

/-! Perform all switches on the same issued graph and permanently
remove the new pairs from the set of available slots. -/

namespace MultiTotal.Switch

open Finset Stage Restore TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {C W S T A D : Finset E}
    {R : Finset V} {L Z : I → Finset V} {β : I → ℝ}
    {Q : V → Finset E} {m : V → ℕ} {d N q μ t : ℕ} {γ : ℝ}
    {B : I → Finset E} {J : Finset (Request V E)} {H : Finset (Finset V)}

set_option maxHeartbeats 600000 in
theorem swaps (stock : Stock G W S L Z) (p : Pads G D R L Z B β J H d N)
    (a : Chosen G A D R J m Q d N q μ γ) (sc : Bounds N d q μ γ)
    (miss : ∀ Y ∈ H, Y ⊆ R →
      |(∑ x ∈ Y, (m x:ℝ)) - q*((Y.card:ℝ)/((N*d:ℕ):ℝ))| ≤ 17*err d)
    (small : ∀ x, (m x:ℝ) ≤ 18*err d) (eq : C = A \ univ.biUnion Q)
    (reg : ∀ x ∈ R, (G.star C x).card + (incoming G Q x \ Q x).card = t)
    (sub : T ⊆ C) (covered : C ⊆ W)
    (cap : ∀ x, (G.star C x).card ≤ d) (low : ∀ x, (G.star W x).card ≤ 2*d)
    (near : ∀ i, ∀ z ∈ Z i, γ*d/3 ≤ (G.star T z).card)
    (cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star T z, G.other z e ∈ L i)
    (simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star T z)) :
    ∃ K U r, Switched G C W S T R Q L Z β d q t γ K U r := by
  have est := p.estimates a sc miss
  obtain ⟨K,X,dx,r,ks,ex,free,lr,bal⟩ :=
    exchange G C T W Q L Z sub covered cap low sc.dp sc.gp sc.area p.size near cross simple
      (fun i => (est i).1) (fun i => (est i).2.1) p.sepL p.sepZ p.sep
  let _ : DecidableRel X.Adj := dx
  obtain ⟨U,us,ue,add,rem⟩ := realize G S X stock.unique (stock.cover X free)
  have fresh := stock.dis.mono covered us
  let f (x : V) := if x ∈ R then r x else 0
  have le (x : V) : f x ≤ r x := by unfold f; split <;> omega
  refine ⟨K,U,f,ks,ex.matching,us,stock.issue ?_,?_,?_,fun x => (le x).trans (lr x),?_,?_⟩
  · rw [ue]
    exact rem
  · intro x hx
    rw [show f x = r x from ite_eq_left hx]
    exact activate_degree ex fresh add x (reg x hx)
  · exact fun _ hx => ite_eq_right hx
  · intro x
    exact (add_le_add le_rfl (Nat.cast_le.mpr (le x))).trans
      (activate_cost ex fresh add a.erase eq small x)
  · intro i
    have pay := (est i).2.2
    rw [← sub_total,← (bal i).1,← (bal i).2] at pay
    exact le_trans (Nat.cast_le.mpr (Nat.add_le_add (sum_le_sum fun x _ => le x)
      (sum_le_sum fun x _ => le x))) pay

end
end MultiTotal.Switch
