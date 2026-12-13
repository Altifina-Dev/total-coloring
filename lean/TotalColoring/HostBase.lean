import TotalColoring.HostBlocks

/-!
# Nonvirtual edges and the host graph

The nonvirtual edges consist of the original edges left by deletion
and the matching of fillers and connectors. None has a short-side end.
-/

namespace TotalColoring.Host.Parts

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {I V : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]

def base (L : ℝ) (d : ℕ) : SimpleGraph (P.Vertex G L d) where
  Adj
  | .inl x, .inl y => (P.keep G).Adj x y
  | .inr (.inl p), .inr (.inl q) => P.peer G p = q
  | _, _ => False
  symm.symm v w := by
    rcases v with x | p | a <;> rcases w with y | q | b <;> try exact id
    · exact fun h => (P.keep G).symm.symm _ _ h
    · exact fun h => h ▸ P.peer_involutive G p
  loopless.irrefl v := by
    rcases v with x | p | a
    · exact (P.keep G).loopless.irrefl x
    · exact P.peer_ne G p
    · exact id

variable {L : ℝ} {d : ℕ}

abbrev host (R : P.Rows G L d) := P.base G L d ⊔ P.virtuals G R

theorem edge_disjoint (R : P.Rows G L d) :
    Disjoint (P.base G L d) (P.virtuals G R) := by
  apply SimpleGraph.disjoint_left.mpr
  intro u v h j
  rcases P.virtuals_adj G R j with ⟨i, x, z, rfl, rfl, _⟩ | ⟨i, x, z, rfl, rfl, _⟩ <;>
    rcases x with a | p | b <;> exact h

theorem original_adj (R : P.Rows G L d) (x y : V) :
    (P.host G R).Adj (.inl x) (.inl y) ↔ (P.keep G).Adj x y := by
  rw [host, sup_adj]
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h
  · exact h
  · rcases P.virtuals_adj G R h with ⟨i, _, z, _, eq, _⟩ | ⟨i, _, z, _, eq, _⟩ <;>
      exact (Sum.inl_ne_inr eq).elim

theorem original_exterior (R : P.Rows G L d) {x : V} (hx : P.exterior x) (y : V) :
    (P.host G R).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  rw [P.original_adj, P.keep_outside G hx]

theorem original_part (R : P.Rows G L d) {x : V} {i : I} (hx : x ∈ P.part i) (y : V) :
    (P.host G R).Adj (.inl x) (.inl y) ↔ G.Adj x y ∧ y ∉ P.part (P.opposite i) := by
  rw [P.original_adj, P.keep_at G hx]

variable [Fintype I] [Fintype V]

theorem base_original (L : ℝ) (d : ℕ) (x : V) :
    (P.base G L d).degree (.inl x) = (P.keep G).degree x := by
  have eq : (P.base G L d).neighborFinset (.inl x) =
      ((P.keep G).neighborFinset x).map (.inl : V ↪ P.Vertex G L d) := by
    ext y
    rw [mem_neighborFinset]
    rcases y with y | p | b <;> simp [base]
  rw [← card_neighborFinset_eq_degree, eq, card_map, card_neighborFinset_eq_degree]

theorem base_port (L : ℝ) (p : P.End G d) :
    (P.base G L d).degree (.inr (.inl p)) = 1 := by
  have eq : (P.base G L d).neighborFinset (.inr (.inl p)) = {.inr (.inl (P.peer G p))} := by
    ext y
    rw [mem_neighborFinset]
    rcases y with y | q | b <;> simp only [base, mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq]
    exact eq_comm
  rw [← card_neighborFinset_eq_degree, eq, card_singleton]

theorem base_other (z : (Σ i, P.Blank G L d i) ⊕ (Σ i, P.Short G L d i)) :
    (P.base G L d).degree (.inr (.inr z)) = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero]
  ext y
  rw [mem_neighborFinset]
  rcases y with y | p | b <;> simp [base]

theorem base_long (i : I) (x : P.Long G L d i) :
    (P.base G L d).degree (P.embed G L d i (.inl x)) = P.prescribed G L d i x := by
  rcases x with x | p | b
  · exact P.base_original G L d _
  · exact P.base_port G L _
  · exact P.base_other G _

theorem base_short (i : I) (z : P.Short G L d i) :
    (P.base G L d).degree (P.embed G L d i (.inr z)) = 0 :=
  P.base_other G _

end

end TotalColoring.Host.Parts
