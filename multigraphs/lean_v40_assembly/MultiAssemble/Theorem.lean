import MultiAssemble.First
import MultiAssemble.Later
import MultiAssemble.Exterior
import MultiType.Theorem
import MultiTotal.AllDegrees

/-! Theorem 1.3 and the large-degree consequence of Theorems
1.3 and 1.4. The threshold is chosen before the vertex and edge
types, including in the regular case. -/

namespace MultiTotal

open scoped Classical

set_option maxHeartbeats 6000000 in
theorem regular_construction :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ {V E : Type} [Fintype V] [Fintype E]
      (G : Graph V E), (∀ x, G.deg x = D) → G.mu ≤ 2 →
        ∃ B : CoreAssembly G (D+2), B.Ready theorem_2_4 := by
  obtain ⟨a,q,ch⟩ := Assemble.choices
  have ap := ch.positive
  obtain ⟨z,N,n,J,c,α,β,γ,zp,width,_,_,_,tiny,D₁,build⟩ :=
    Graph.theorem_5_8 a (a/400) ch.tiny (by positivity) le_rfl ch.row q
      (fun i _ => ch.pos i) (fun i _ => ch.small i)
  obtain ⟨D₂,threshold⟩ := ch.eventually N J z
  refine ⟨max 1 (max D₁ D₂),by omega,?_⟩
  intro D hd V E _ _ G reg mu
  obtain ⟨left,right⟩ := max_le_iff.mp (max_le_iff.mp hd).2
  obtain ⟨p,r,pal,sc,sz,host⟩ := build D left
  obtain ⟨X,concl,A,f,_,v,u,all⟩ := host G reg mu
  let e : (Fin r ⊕ Fin p) ≃ Fin (D+2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal])
  have large := threshold D right
  exact X.assemble c A v u e all.proper all.free
    (X.first_application c concl sc ch large width mu all e)
    (X.later_application c concl reg sc ch large width mu all zp sz tiny e)

/-- For all sufficiently large maximum degrees, every finite loopless
multigraph of multiplicity at most two admits a total coloring with
at most two more colors than its maximum degree. -/
theorem theorem_1_3 : Theorem13 := by
  obtain ⟨D,pos,work⟩ := regular_construction
  apply theorem13_of_cores pos
  intro V E _ _ G reg mu large
  exact work G.delta large G reg mu

theorem total_coloring_range :
    ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      D ≤ G.delta ∨ 3 ≤ G.mu → G.chi ≤ G.delta + G.mu + 1 :=
  vizing_range theorem_1_3 theorem_1_4

/-- Theorem 1.6 for maximum multiplicity at most two, with the
threshold on the maximum of the two parameters in the paper. -/
theorem theorem_1_6_two :
    ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.mu ≤ 2 → D ≤ max G.delta (G.index - 1) →
        G.chi ≤ max (G.delta + 2) (G.index + 1) := by
  obtain ⟨d,pos,ok⟩ := theorem_1_3
  refine ⟨d+1,by omega,?_⟩
  intro V E _ _ G mu large
  have := G.vizing
  exact (ok G mu (by omega)).trans (le_max_left _ _)

/-- It remains to construct the coloring at higher fixed multiplicity
on regular graphs satisfying the odd cut condition. -/
theorem theorem16_of_larger
    (step : ∀ m : ℕ, 3 ≤ m → ∃ D : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
        (∀ v, G.deg v = G.delta) → 3 ≤ G.mu → G.mu ≤ m → D ≤ G.delta → G.OddCuts →
          G.chi ≤ G.delta + 2) : Theorem16 := by
  obtain ⟨d,_,two⟩ := theorem_1_3
  apply theorem16_of_parallel
  intro m _
  obtain ⟨D,work⟩ := step (max m 3) (le_max_right _ _)
  refine ⟨max D d,?_⟩
  intro V E _ _ G reg _ mu large cuts
  by_cases low : G.mu ≤ 2
  · exact two G low (by omega)
  exact work G reg (by omega) (by omega) (by omega) cuts

end MultiTotal
