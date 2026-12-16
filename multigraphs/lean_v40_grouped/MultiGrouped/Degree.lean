import MultiGrouped.Support

/-! No boundary incidences are lost on compression. The formula
also gives degree zero for a representative that received no vertices. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

namespace Support

variable (S : Support C G H A d) (B : Packing C G μ d θ) [Fintype V] [Fintype U]

theorem rep_degree (j : J) (t : B.Keys j) :
    ((S.graph B).deg (.inr ⟨j,t⟩):ℝ) =
      ∑ x ∈ (C.body j).filter (fun x => (B.label j).f x = t),
        ((G.star (G.keptEdges P) x).card:ℝ) := by
  let f : V ↪ V ⊕ U := ⟨Sum.inl,Sum.inl_injective⟩
  let T := (C.body j).filter fun x => (B.label j).f x = t
  have eq : (univ.filter fun x : V ⊕ U => B.project x = .inr ⟨j,t⟩) = T.map f := by
    ext x
    simp only [mem_filter,mem_univ,true_and,B.rep_iff,mem_map,T,f,Function.Embedding.coeFn_mk]
    grind
  rw [graph,H.push_deg,eq,sum_map,Nat.cast_sum]
  exact sum_congr rfl fun x hx => congrArg (Nat.cast : ℕ → ℝ)
    (S.load j x (mem_filter.mp hx).1)

theorem rep_bound (j : J) (t : B.Keys j) :
    ((S.graph B).deg (.inr ⟨j,t⟩):ℝ) ≤ 8*θ*d := by
  rw [S.rep_degree B]
  exact (B.label j).load t

end Support
end
end MultiTotal.Graph
