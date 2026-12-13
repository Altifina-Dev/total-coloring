import TotalColoring.SwitchClasses
import TotalColoring.KempeEnds
import TotalColoring.KempePairs

/-! Join the two color classes by pairing opposite ends within parts.
Each vertex has at most two neighbors in the resulting graph. Each
component therefore has at most two unpaired ends. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} {G : SimpleGraph V} (A : Classes G C) (a b : C)

def used (x : V) : Prop := ∃ y, A.edge a x y

theorem used_iff_not_free (x : V) : used A a x ↔ ¬A.free a x := by
  simp [used, Classes.free]

theorem free_iff_not_used (x : V) : A.free a x ↔ ¬used A a x := by
  simp [used, Classes.free]

variable {parts : Finset (Finset V)} (H : Pairing parts (used A a) (used A b))

def chains : SimpleGraph V where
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

instance chainsDecidable : DecidableRel (chains A a b H).Adj :=
  fun _ _ => Classical.propDecidable _

theorem chains_adj (x y : V) : (chains A a b H).Adj x y ↔
    A.edge a x y ∨ A.edge b x y ∨ H.R x y := Iff.rfl

private theorem two_sets (s : Finset V) (P Q : V → Prop)
    (left : ∀ y z, P y → P z → y = z) (right : ∀ y z, Q y → Q z → y = z)
    (cover : ∀ y ∈ s, P y ∨ Q y) : s.card ≤ 2 := by
  have one : (s.filter P).card ≤ 1 :=
    card_le_one.mpr fun y hy z hz => left y z (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have other : (s.filter fun y => ¬ P y).card ≤ 1 := by
    have hit (y : V) (hy : y ∈ s.filter fun t => ¬ P t) : Q y :=
      (cover y (mem_filter.mp hy).1).resolve_left (mem_filter.mp hy).2
    exact card_le_one.mpr fun y hy z hz => right y z (hit y hy) (hit z hz)
  rw [← card_filter_add_card_filter_not (s := s) P]
  exact Nat.add_le_add one other

variable [Fintype V]

theorem chains_degree (x : V) : (chains A a b H).degree x ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases paired : ∃ y, H.R x y
  · obtain ⟨y, hy⟩ := paired
    rcases H.opposite hy with h | h
    · refine two_sets _ (A.edge a x) (H.R x) (fun _ _ => A.unique) (fun _ _ => H.unique) ?_
      intro z hz
      rw [SimpleGraph.mem_neighborFinset, chains_adj] at hz
      exact hz.imp_right fun hz' => hz'.resolve_left fun e => h.1.2 ⟨z, e⟩
    · refine two_sets _ (A.edge b x) (H.R x) (fun _ _ => A.unique) (fun _ _ => H.unique) ?_
      intro z hz
      rw [SimpleGraph.mem_neighborFinset, chains_adj] at hz
      exact hz.resolve_left fun e => h.1.2 ⟨z, e⟩
  · refine two_sets _ (A.edge a x) (A.edge b x) (fun _ _ => A.unique) (fun _ _ => A.unique) ?_
    intro z hz
    rw [SimpleGraph.mem_neighborFinset, chains_adj] at hz
    exact hz.imp_right fun hz' => hz'.resolve_right fun e => paired ⟨z, e⟩

theorem chains_end_degree (x : V) (pure : used A a x ↔ ¬ used A b x)
    (unpaired : ¬∃ y, H.R x y) : (chains A a b H).degree x ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have ordinary (y : V) (hy : y ∈ (chains A a b H).neighborFinset x) :
      A.edge a x y ∨ A.edge b x y := by
    rw [SimpleGraph.mem_neighborFinset, chains_adj] at hy
    exact hy.imp_right fun h => h.resolve_right fun e => unpaired ⟨y, e⟩
  apply card_le_one.mpr
  intro y hy z hz
  rcases ordinary y hy with ay | by' <;> rcases ordinary z hz with az | bz
  · exact A.unique ay az
  · exact (pure.mp ⟨y, ay⟩ ⟨z, bz⟩).elim
  · exact (pure.mp ⟨z, az⟩ ⟨y, by'⟩).elim
  · exact A.unique by' bz

theorem chains_ends_le (c : (chains A a b H).ConnectedComponent) :
    (univ.filter fun x => (chains A a b H).connectedComponentMk x = c ∧
      (used A a x ↔ ¬ used A b x) ∧ ¬∃ y, H.R x y).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (ends_le _ (chains_degree A a b H) c)
  intro x hx
  obtain ⟨hu, eq, pure, unpaired⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu, eq, chains_end_degree A a b H x pure unpaired⟩

end
end TotalColoring.Kempe
