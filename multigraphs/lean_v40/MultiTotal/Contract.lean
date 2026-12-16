import MultiTotal.ContractGraph

/-!
# Contracting one odd set of maximum surplus

Odd sets containing the new vertex lift to odd sets of the original graph.
The surplus increases by precisely the surplus of the contracted set, so
none of those quotient sets has positive surplus. Outside sets inherit the
original density estimate. This allows successive single contractions.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (S : Finset V) (X : Finset (CVertex S))

theorem mem_contract_inside (e : G.CEdge S) :
    e ∈ (G.contract S).inside X ↔ e.val ∈ G.inside (liftSet S X) := by
  simp only [inside, mem_filter, mem_univ, true_and, mem_liftSet]
  rfl

theorem contract_inside :
    ((G.contract S).inside X).card = (G.inside (liftSet S X) \ G.inside S).card := by
  refine card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    exact mem_sdiff.mpr ⟨(G.mem_contract_inside S X e).mp he, (mem_sdiff.mp e.property).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    obtain ⟨h, hn⟩ := mem_sdiff.mp he
    exact ⟨⟨e, mem_sdiff.mpr ⟨mem_univ _, hn⟩⟩, (G.mem_contract_inside S X _).mpr h, rfl⟩

theorem contract_inside_of_mem (hx : none ∈ X) :
    ((G.contract S).inside X).card + (G.inside S).card = (G.inside (liftSet S X)).card := by
  rw [contract_inside]
  apply card_sdiff_add_card_eq_card
  intro e he
  obtain ⟨_, ha, hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _, subset_liftSet S X hx ha, subset_liftSet S X hx hb⟩

theorem contract_inside_of_notMem (hx : none ∉ X) :
    ((G.contract S).inside X).card = (G.inside (liftSet S X)).card := by
  rw [contract_inside]
  have disj : Disjoint (G.inside (liftSet S X)) (G.inside S) := by
    apply disjoint_left.mpr
    intro e he hs
    exact disjoint_left.mp (disjoint_liftSet S X hx)
      (mem_filter.mp he).2.1 (mem_filter.mp hs).2.1
  rw [sdiff_eq_self_of_disjoint disj]

theorem contract_surplus (r : ℕ) (hx : none ∈ X) :
    G.surplus r (liftSet S X) = G.surplus r S + (G.contract S).surplus r X := by
  have pos := card_pos.mpr ⟨none, hx⟩
  have cnt := liftSet_card_of_mem S X hx
  have eq : ((liftSet S X).card : ℤ) = (X.card : ℤ) - 1 + (S.card : ℤ) := by omega
  unfold surplus
  rw [eq, ← G.contract_inside_of_mem S X hx, Nat.cast_add]
  ring

theorem contract_controlled {r p : ℕ} (hc : G.Controlled r p)
    (hp : G.Peak r S) : (G.contract S).Controlled r p := by
  intro Y ho hs hpos
  by_cases hy : none ∈ Y
  · have odd : Odd (liftSet S Y).card := by
      rw [liftSet_card_of_mem S Y hy]
      obtain ⟨i, hi⟩ := ho
      obtain ⟨j, hj⟩ := hp.odd
      exact ⟨i + j, by omega⟩
    have le := hp.best _ odd
    rw [G.contract_surplus S Y r hy] at le
    omega
  · have cv := liftSet_card_of_notMem S Y hy
    have ce := G.contract_inside_of_notMem S Y hy
    have positive : 0 < G.surplus r (liftSet S Y) := by
      unfold surplus at hpos ⊢
      rw [cv, ← ce]
      exact hpos
    have b := hc (liftSet S Y) (cv.symm ▸ ho) (cv.symm ▸ hs) positive
    rw [cv, ← ce] at b
    exact b

/-- Single contraction for the induction in Theorem 1.4. -/
theorem contraction {r p d : ℕ} {S : Finset V} (hd : G.delta ≤ d)
    (hc : G.Controlled r p) (hp : G.Peak r S) (hb : (G.boundary S).card ≤ d) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (H : Graph W F),
      Fintype.card W < Fintype.card V ∧ H.delta ≤ d ∧ H.Controlled r p ∧
        (∀ k, H.Total k → ∃ z u c, G.Exterior S k z u c) :=
  ⟨CVertex S, G.CEdge S, inferInstance, inferInstance, G.contract S, contract_order S hp.size,
    G.contract_degree S hd hb, G.contract_controlled S hc hp, fun _ => G.contract_exterior S⟩

end
end MultiTotal.Graph
