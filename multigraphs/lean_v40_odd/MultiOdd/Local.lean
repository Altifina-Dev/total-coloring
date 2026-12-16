import MultiOdd.Center

/-! Local contribution of a replacement group in the ambient graph. -/

namespace MultiTotal.Odd

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype E] [Fintype C]
    (G : Graph V E) (p : ℕ) (U S : Finset V) (y : V) (f : C ↪ V)
    (g : C → ℕ) {z k e τ b : ℕ} {θ : ℝ}

theorem center_card (group : S = insert y (univ.map f)) (away : y ∉ univ.map f) :
    (U ∩ S).card = (present f U).card + if y ∈ U then 1 else 0 := by
  have eq : U ∩ univ.map f = (present f U).map f := by
    ext x
    simp only [mem_inter,mem_map,mem_univ,true_and,mem_present]
    grind
  by_cases hy : y ∈ U
  · have ins : U ∩ S = insert y (U ∩ univ.map f) := by
      rw [group]
      ext x
      simp only [mem_inter,mem_insert]
      grind
    rw [ins,card_insert_of_notMem (by simp [away]),eq,card_map]
    simp [hy]
  · have same : U ∩ S = U ∩ univ.map f := by
      rw [group]
      ext x
      simp only [mem_inter,mem_insert]
      grind
    rw [same,eq,card_map]
    simp [hy]

theorem center_full :
    Fintype.card C - (present f U).card = 0 ↔ univ.map f ⊆ U := by
  constructor
  · intro h x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    have le := card_le_univ (present f U)
    have all : present f U = univ := eq_univ_of_card _ (by omega)
    exact (mem_present f U).mp (by rw [all]; exact mem_univ i)
  · intro h
    have all : present f U = univ := by
      ext i
      exact iff_of_true ((mem_present f U).mpr (h (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))
        (mem_univ _)
    rw [all,card_univ,Nat.sub_self]

theorem local_contribution (group : S = insert y (univ.map f)) (away : y ∉ univ.map f)
    (deg : G.deg y = z) (closed : G.star univ y ⊆ G.inside S)
    (reps : ∀ x, slack G p (f x) = g x)
    (cross : e * layer p k ≤ (G.boundary U ∩ G.inside (univ.map f)).card)
    (total : ∑ x, g x = τ) (cap : ∀ x, 0.45*(p:ℝ) < (τ:ℝ) - g x)
    (div : Division k (min (present f U).card (Fintype.card C - (present f U).card)) e)
    (big : 1000 ≤ k) (size : 100*k ≤ p) (h : Slack p b θ z τ)
    (small : θ ≤ 1/100) (room : 4 ≤ θ*p) (met : (U ∩ S).Nonempty) :
    Contribution p θ (present f U).card (Fintype.card C - (present f U).card)
      (decide (y ∈ U)) (charge G p U S) := by
  refine contribution_of_sum (present f U) rfl total cap div big size h small room ?_
    (center_lower G p U S y f g group away deg closed reps cross)
  by_cases hy : y ∈ U
  · exact Or.inr (decide_eq_true hy)
  have pos := card_pos.mpr met
  rw [center_card U S y f group away] at pos
  exact Or.inl (by simpa [hy] using pos)

end
end MultiTotal.Odd
