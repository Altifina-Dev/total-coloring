import TotalColoring.BalanceData

/-! Section 6. Reversing the indicator on a side preserves the
vertices incident to exactly one of the two colors. Each such vertex
has room for one pairing edge. The unpaired ends are still ordinary
ends of the resulting paths. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
open private two_sets from TotalColoring.KempeGraph
open private loose_mem from TotalColoring.KempeSingle
noncomputable section

variable {V C : Type} {G : SimpleGraph V} (A : Classes G C) (a b : C)
    {coarse : Finset (Finset V)} {flip : V → Prop}
    (H : Pairing coarse (signed flip (used A a)) (signed flip (used A b)))

def trails : SimpleGraph V where
  Adj x y := A.edge a x y ∨ A.edge b x y ∨ H.R x y
  symm.symm _ _ h := by
    rcases h with ha | hb | hp
    · exact .inl (A.symm ha)
    · exact .inr (.inl (A.symm hb))
    · exact .inr (.inr (H.symm hp))
  loopless.irrefl _ h := by
    rcases h with ha | hb | hp
    · exact (A.sub ha).ne rfl
    · exact (A.sub hb).ne rfl
    · rcases H.opposite hp with h | h <;> exact h.1.2 h.2.1

instance trailsDecidable : DecidableRel (trails A a b H).Adj :=
  fun _ _ => Classical.propDecidable _

theorem trails_adj (x y : V) : (trails A a b H).Adj x y ↔
    A.edge a x y ∨ A.edge b x y ∨ H.R x y := Iff.rfl

private theorem signed_end {P Q : V → Prop} {x : V}
    (h : (signed flip P x ∧ ¬ signed flip Q x) ∨ (signed flip Q x ∧ ¬ signed flip P x)) :
    P x ↔ ¬ Q x := by
  apply (signed_pure flip P Q x).mp
  rcases h with ⟨p, q⟩ | ⟨q, p⟩
  · exact ⟨fun _ => q, fun _ => p⟩
  · exact ⟨fun h => (p h).elim, fun h => (h q).elim⟩

private theorem unique_end (x : V) (pure : used A a x ↔ ¬ used A b x) (y z : V)
    (hy : A.edge a x y ∨ A.edge b x y) (hz : A.edge a x z ∨ A.edge b x z) : y = z := by
  rcases hy with ay | by' <;> rcases hz with az | bz
  · exact A.unique ay az
  · exact (pure.mp ⟨y, ay⟩ ⟨z, bz⟩).elim
  · exact (pure.mp ⟨z, az⟩ ⟨y, by'⟩).elim
  · exact A.unique by' bz

variable [Fintype V]

theorem trails_degree (x : V) : (trails A a b H).degree x ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases paired : ∃ y, H.R x y
  · obtain ⟨y, hy⟩ := paired
    have pure : used A a x ↔ ¬ used A b x :=
      signed_end ((H.opposite hy).imp And.left And.left)
    refine two_sets _ (fun z => A.edge a x z ∨ A.edge b x z) (H.R x)
      (unique_end A a b x pure) (fun _ _ => H.unique) ?_
    intro z hz
    rw [SimpleGraph.mem_neighborFinset, trails_adj] at hz
    exact or_assoc.mpr hz
  · refine two_sets _ (A.edge a x) (A.edge b x) (fun _ _ => A.unique) (fun _ _ => A.unique) ?_
    intro z hz
    rw [SimpleGraph.mem_neighborFinset, trails_adj] at hz
    exact hz.imp_right fun h => h.resolve_right fun e => paired ⟨z, e⟩

theorem trails_end_degree (x : V) (pure : used A a x ↔ ¬ used A b x)
    (unpaired : ¬∃ y, H.R x y) : (trails A a b H).degree x ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have ordinary (y : V) (hy : y ∈ (trails A a b H).neighborFinset x) :
      A.edge a x y ∨ A.edge b x y := by
    rw [SimpleGraph.mem_neighborFinset, trails_adj] at hy
    exact hy.imp_right fun h => h.resolve_right fun e => unpaired ⟨y, e⟩
  exact card_le_one.mpr fun y hy z hz =>
    unique_end A a b x pure y z (ordinary y hy) (ordinary z hz)

theorem trails_ends_le (c : (trails A a b H).ConnectedComponent) :
    (univ.filter fun x => (trails A a b H).connectedComponentMk x = c ∧
      (used A a x ↔ ¬ used A b x) ∧ ¬∃ y, H.R x y).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (ends_le _ (trails_degree A a b H) c)
  intro x hx
  obtain ⟨hu, eq, pure, unpaired⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu, eq, trails_end_degree A a b H x pure unpaired⟩

theorem trail_loose_le (c : (trails A a b H).ConnectedComponent) (S : Finset V) :
    (H.loose (fun x => (trails A a b H).connectedComponentMk x = c) S).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (trails_ends_le A a b H c)
  intro x hx
  obtain ⟨_, hit, side, no⟩ := loose_mem hx
  exact mem_filter.mpr ⟨mem_univ _, hit, signed_end side, no⟩

end
end TotalColoring.Kempe
