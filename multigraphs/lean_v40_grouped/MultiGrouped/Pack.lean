import MultiFactors.Pack
import MultiTotalNext.RoundTrace

/-! Assign a shore to representatives. Every edge name contributes
to the loads, while each distinct neighbor forbids one representative. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V E : Type} [DecidableEq V] (G : Graph V E)

theorem pack_names (S : Finset V) (A : Finset E) {b u : ℝ} {r : ℕ}
    (bn : 0 ≤ b) (up : 0 < u)
    (wt : ∀ x ∈ S, ((G.star A x).card:ℝ) ≤ 2*u)
    (total : (∑ x ∈ S, ((G.star A x).card:ℝ)) ≤ b)
    (room : Real.sqrt (2*b) + b/(6*u) < (r:ℝ)) :
    ∃ f : V → Fin r,
      (∀ e ∈ A, G.a e ∈ S → G.b e ∈ S → f (G.a e) ≠ f (G.b e)) ∧
      ∀ i, ∑ x ∈ S.filter (fun x => f x = i), ((G.star A x).card:ℝ) ≤ 8*u := by
  have edges : (∑ x ∈ S, ((S.filter ((G.view A).Adj x)).card:ℝ)) ≤ b := by
    refine (sum_le_sum ?_).trans total
    intro x _
    let opp (e : E) := if G.a e = x then G.b e else G.a e
    have sub : S.filter ((G.view A).Adj x) ⊆ (G.star A x).image opp := by
      intro y hy
      obtain ⟨e,he,h⟩ := (mem_filter.mp hy).2
      rcases h with ⟨a,b⟩ | ⟨a,b⟩
      · exact mem_image.mpr ⟨e,G.mem_star.mpr ⟨he,.inl a⟩,by simp [opp,a,b]⟩
      · have ne : G.a e ≠ x := fun eq => G.ne e (eq.trans b.symm)
        exact mem_image.mpr ⟨e,G.mem_star.mpr ⟨he,.inr b⟩,by unfold opp; rw [ite_eq_right ne,a]⟩
    exact Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
  obtain ⟨f,proper,load⟩ := Division.pack S (G.view A) (fun x => ((G.star A x).card:ℝ))
    bn up (fun x hx => ⟨Nat.cast_nonneg _,wt x hx⟩) total edges room
  exact ⟨f,fun e he ha hb => proper _ ha _ hb ⟨e,he,.inl ⟨rfl,rfl⟩⟩,load⟩

end MultiTotal.Graph
