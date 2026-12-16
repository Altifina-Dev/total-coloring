import MultiTotalNext.RoundTrace
import TotalColoring.SplitRemainder

/-!
# Connected tests for sets of named edges

Use the simple support only for connectivity. The edge sums, including
the ones across the component split, count every name separately. Adapted
from v66 SplitComponents and SplitRemainder.
-/

namespace MultiTotal.Factor

open Finset SimpleGraph TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type}

private theorem separate (G : SimpleGraph V) (S : Finset V) (ne : S.Nonempty)
    (disconnected : ¬(G.induce (S : Set V)).Connected) :
    ∃ P : V → Prop, (∃ x ∈ S, P x) ∧ (∃ y ∈ S, ¬P y) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (P x ↔ P y) := by
  obtain ⟨x, hx⟩ := ne
  let H := G.induce (S : Set V)
  let u : ↥(S : Set V) := ⟨x, hx⟩
  have fail : ¬∀ v, H.Reachable u v := fun h =>
    disconnected (H.connected_iff_exists_forall_reachable.mpr ⟨u, h⟩)
  obtain ⟨v, hv⟩ := not_forall.mp fail
  let P (y : V) := ∃ hy : y ∈ S, H.Reachable u ⟨y, hy⟩
  refine ⟨P, ⟨x, hx, hx, .rfl⟩, ⟨v.val, v.property, fun ⟨_, h⟩ => hv h⟩, ?_⟩
  intro y hy z hz adj
  have step : H.Adj ⟨y, hy⟩ ⟨z, hz⟩ := adj
  exact ⟨fun ⟨_, h⟩ => ⟨hz, h.trans step.reachable⟩,
    fun ⟨_, h⟩ => ⟨hy, h.trans step.symm.reachable⟩⟩

variable (G : Graph V E) (A : Finset E)

def inSet (S : Finset V) (e : E) : Prop := G.a e ∈ S ∧ G.b e ∈ S

def part (S : Finset V) := A.filter (inSet G S)

theorem mass_part (S : Finset V) : mass A (inSet G S) = (part G A S).card := rfl

theorem mass_card [Fintype E] [DecidableEq E] (S : Finset V) :
    mass A (inSet G S) = ((G.inside S ∩ A).card : ℝ) := by
  apply congrArg (fun U : Finset E => (U.card : ℝ))
  ext e
  simp [inSet, Graph.inside, and_comm]

theorem part_cap {k : ℕ} (reg : ∀ x, (G.star A x).card = k)
    (S : Finset V) : (part G A S).card ≤ k * S.card := by
  have sub : part G A S ⊆ S.biUnion (G.star A) := by
    intro e he
    obtain ⟨h, p, _⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨G.a e, p, G.mem_star.mpr ⟨h, .inl rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simp [reg, mul_comm]

theorem view_degree [Fintype V] (x : V) :
    (G.view A).degree x ≤ (G.star A x).card := by
  rw [← card_neighborFinset_eq_degree]
  let opp (e : E) := if G.a e = x then G.b e else G.a e
  refine le_trans (card_le_card ?_) (card_image_le (s := G.star A x) (f := opp))
  intro y hy
  obtain ⟨e, he, hj⟩ := (mem_neighborFinset _ _ _).mp hy
  unfold Graph.Joins at hj
  refine mem_image.mpr ⟨e, G.mem_star.mpr ⟨he, by unfold Graph.Inc; grind⟩, ?_⟩
  unfold opp
  grind

private theorem part_filter (S : Finset V) (P : V → Prop) [DecidablePred P]
    (same : ∀ e ∈ part G A S, P (G.a e) ↔ P (G.b e)) :
    part G A (S.filter P) = (part G A S).filter fun e => P (G.a e) := by
  ext e
  constructor
  · intro h
    obtain ⟨he, h₁, h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he, (mem_filter.mp h₁).1, (mem_filter.mp h₂).1⟩,
      (mem_filter.mp h₁).2⟩
  · intro h
    obtain ⟨he, hp⟩ := mem_filter.mp h
    obtain ⟨hE, h₁, h₂⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hE, mem_filter.mpr ⟨h₁, hp⟩, mem_filter.mpr ⟨h₂, (same e he).mp hp⟩⟩

theorem collect (adj : ∀ e ∈ A, (G.view A).Adj (G.a e) (G.b e)) (w : E → ℝ) {N : ℕ} {a : ℝ}
    (bound : ∀ S : Finset V, S.Nonempty → S.card ≤ N → ((G.view A).induce (S : Set V)).Connected →
      |∑ e ∈ part G A S, w e| ≤ a * S.card)
    (S : Finset V) (size : S.card ≤ N) : |∑ e ∈ part G A S, w e| ≤ a * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · have h : part G A ∅ = ∅ := by ext e; simp [part, inSet]
      simp [h]
    by_cases connected : ((G.view A).induce (S : Set V)).Connected
    · exact bound S ne size connected
    obtain ⟨P, ⟨x, hx, px⟩, ⟨y, hy, py⟩, along⟩ := separate (G.view A) S ne connected
    let T := S.filter P
    let U := S.filter fun z => ¬P z
    have ts : T ⊂ S := ⟨filter_subset _ _, fun h => py (mem_filter.mp (h hy)).2⟩
    have us : U ⊂ S := ⟨filter_subset _ _, fun h => (mem_filter.mp (h hx)).2 px⟩
    have same (e) (he : e ∈ part G A S) : P (G.a e) ↔ P (G.b e) := by
      obtain ⟨h, p, q⟩ := mem_filter.mp he
      exact along _ p _ q (adj e h)
    have add : (∑ e ∈ part G A T, w e) + (∑ e ∈ part G A U, w e) =
        ∑ e ∈ part G A S, w e := by
      rw [part_filter G A S P same, part_filter G A S (fun z => ¬P z)
        (fun e h => not_congr (same e h))]
      exact sum_filter_add_sum_filter_not _ _ _
    have count : T.card + U.card = S.card := card_filter_add_card_filter_not P
    rw [← add]
    refine (abs_add_le _ _).trans ((add_le_add (ih T ts ((card_le_card ts.1).trans size))
      (ih U us ((card_le_card us.1).trans size))).trans_eq ?_)
    rw [← mul_add, ← Nat.cast_add, count]

variable {A U : Finset E} [DecidableEq E]

theorem dev_sum (sub : U ⊆ A) (S : Finset V) :
    deviation A U (inSet G S) =
      ∑ e ∈ part G A S, ((if e ∈ U then (1 : ℝ) else 0) - 1 / 2) := by
  have eq : (part G A S).filter (fun e => e ∈ U) = part G U S := by
    ext e
    simp only [part, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  rw [deviation, mass_part, mass_part, sum_sub_distrib, ← sum_filter, eq,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [DecidableEq E] in
theorem dev_all (sub : U ⊆ A) {N : ℕ} {a : ℝ}
    (bound : ∀ S : Finset V, S.Nonempty → S.card ≤ N → ((G.view A).induce (S : Set V)).Connected →
      |deviation A U (inSet G S)| ≤ a * S.card)
    (S : Finset V) (size : S.card ≤ N) : |deviation A U (inSet G S)| ≤ a * S.card := by
  simp_rw [dev_sum G sub] at bound ⊢
  exact collect G A (fun e he => ⟨e, he, .inl ⟨rfl,rfl⟩⟩) _ bound S size

end
end MultiTotal.Factor
