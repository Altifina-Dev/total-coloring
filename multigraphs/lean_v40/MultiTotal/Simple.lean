import MultiTotal.Statements
import TotalColoring.Theorem

/-! Transport of the audited v66 theorem to graphs with named edges.
The edge names can be forgotten exactly when no pair is repeated. -/

namespace MultiTotal.Graph

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E)

def underlying : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, G.Inc x e ∧ G.Inc y e
  symm := by
    constructor
    rintro x y ⟨hne, e, hx, hy⟩
    exact ⟨hne.symm, e, hy, hx⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def name (e : E) : G.underlying.edgeSet :=
  ⟨s(G.a e, G.b e), G.ne e, e, Or.inl rfl, Or.inr rfl⟩

theorem mem_name {e : E} {x : V} : x ∈ (G.name e : Sym2 V) ↔ G.Inc x e := by
  simp only [name, Sym2.mem_iff, Inc, eq_comm]

def other (x : V) (e : E) : V := if G.a e = x then G.b e else G.a e

theorem other_spec {x : V} {e : E} (_h : G.Inc x e) :
    x ≠ G.other x e ∧ G.Inc (G.other x e) e := by
  unfold other
  split
  · rename_i he
    exact ⟨he ▸ G.ne e, Or.inr rfl⟩
  · rename_i he
    exact ⟨Ne.symm he, Or.inl rfl⟩

variable [Fintype V] [Fintype E]

private theorem unique (hm : G.mu ≤ 1) {x y : V} (hne : x ≠ y)
    {e f : E} (he : G.Inc x e) (hey : G.Inc y e)
    (hf : G.Inc x f) (hfy : G.Inc y f) : e = f :=
  card_le_one.mp ((G.bundle_le x y).trans hm) e
    (mem_filter.mpr ⟨mem_univ _, hne, he, hey⟩) f
    (mem_filter.mpr ⟨mem_univ _, hne, hf, hfy⟩)

theorem name_injective (hm : G.mu ≤ 1) : Function.Injective G.name := by
  intro e f eq
  apply G.unique hm (G.ne e) (Or.inl rfl) (Or.inr rfl)
  · apply G.mem_name.mp
    rw [← eq]
    exact G.mem_name.mpr (Or.inl rfl)
  · apply G.mem_name.mp
    rw [← eq]
    exact G.mem_name.mpr (Or.inr rfl)

theorem degree_underlying (hm : G.mu ≤ 1) (x : V) [DecidableRel G.underlying.Adj] :
    G.underlying.degree x = G.deg x := by
  rw [← card_neighborFinset_eq_degree]
  symm
  apply card_bij (fun e _ => G.other x e)
  · intro e he
    have h := (G.mem_star.mp he).2
    exact (mem_neighborFinset _ _ _).mpr ⟨(G.other_spec h).1, e, h, (G.other_spec h).2⟩
  · intro e he f hf eq
    have h := (G.mem_star.mp he).2
    have h' := (G.mem_star.mp hf).2
    exact G.unique hm (G.other_spec h).1 h (G.other_spec h).2 h' (eq.symm ▸ (G.other_spec h').2)
  · intro y hy
    obtain ⟨hne, e, hx, hey⟩ := (mem_neighborFinset _ _ _).mp hy
    refine ⟨e, G.mem_star.mpr ⟨mem_univ _, hx⟩, ?_⟩
    unfold other
    rcases hx with h|h <;> rcases hey with h'|h'
    · exact (hne (h.symm.trans h')).elim
    · simp [h, h']
    · simp [h', Ne.symm hne]
    · exact (hne (h.symm.trans h')).elim

theorem maxDegree_underlying (hm : G.mu ≤ 1) [DecidableRel G.underlying.Adj] :
    G.underlying.maxDegree = G.delta := by
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro x
    rw [G.degree_underlying hm x]
    exact G.deg_le x
  · apply Finset.sup_le
    intro x _
    rw [← G.degree_underlying hm x]
    exact degree_le_maxDegree _ _

/-- The simple subcase of Theorems 1.3 and 1.6. -/
theorem simple_large :
    ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.mu ≤ 1 → D ≤ G.delta → G.chi ≤ G.delta + 2 := by
  obtain ⟨D, bound⟩ := TotalColoring.total_coloring.{0}
  refine ⟨D + 1, Nat.succ_pos _, ?_⟩
  intro V E _ _ G hm hd
  have large : D ≤ G.underlying.maxDegree := by rw [G.maxDegree_underlying hm]; omega
  obtain ⟨u, c, ok⟩ := bound G.underlying large
  rw [← G.maxDegree_underlying hm]
  apply Total.chi_le
  refine ⟨fun v => (u v).val, fun e => (c (G.name e)).val,
    ⟨fun v => (u v).isLt, fun e h => ?_⟩, ?_, ?_⟩
  · exact u.valid (show G.underlying.Adj (G.a e) (G.b e) from
      ⟨G.ne e, e, Or.inl rfl, Or.inr rfl⟩) (Fin.ext h)
  · intro v e he f hf eq
    by_contra hne
    exact c.valid (lineGraph_adj_iff_exists.mpr
      ⟨fun h => hne (G.name_injective hm h), v,
        G.mem_name.mpr (G.mem_star.mp he).2, G.mem_name.mpr (G.mem_star.mp hf).2⟩) (Fin.ext eq)
  · exact fun e => ⟨(c (G.name e)).isLt,
      fun v hv h => ok _ _ (G.mem_name.mpr hv) (Fin.ext h.symm)⟩

end
end MultiTotal.Graph
