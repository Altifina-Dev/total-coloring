import MultiGroup.Assign
import MultiGroup.Counts
import MultiTotalNext.RoundSets

/-! Identification of the original ends. Degrees count all names
even though the adjacency restriction only concerns distinct pairs. -/

namespace MultiTotal.Group

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] (G : Graph V E) (D : Finset E)

def incidences (S : Finset V) := ∑ x ∈ S, (G.star D x).card

def Valid {C : Type} [DecidableEq C] (S : Finset V) (p : ℕ) (f : V → C) : Prop :=
  (∀ c, (loadAt S (fun x => (G.star D x).card) f c : ℝ) ≤ p/100) ∧
  ∀ e ∈ D, G.a e ∈ S → G.b e ∈ S → f (G.a e) ≠ f (G.b e)

variable {p b k : ℕ} {S A B : Finset V}

theorem assign_names (pos : 0 < (p:ℝ)) (sum : incidences G D S ≤ b)
    (degree : ∀ x ∈ S, ((G.star D x).card : ℝ) ≤ p/200)
    (space : 200*(b:ℝ)/p + Real.sqrt (2*(b:ℝ)) < k) :
    ∃ f : V → Fin k, Valid G D S p f := by
  have edges : (∑ x ∈ S, (S.filter ((G.view D).Adj x)).card) ≤ 2*b := by
    refine le_trans (b := incidences G D S) ?_ (sum.trans (by omega))
    unfold incidences
    refine sum_le_sum (fun x _ => ?_)
    refine le_trans ?_ (Factor.view_degree G D x)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card fun _ h => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp h).2
  unfold incidences at sum
  obtain ⟨f,load,proper⟩ := assign (Fin k) pos sum degree edges
    (by rwa [Fintype.card_fin])
  exact ⟨f,load,fun e he ha hb => proper _ ha _ hb ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩

theorem ordinary_classes (pos : 0 < (p:ℝ)) (sum : incidences G D S ≤ b)
    (degree : ∀ x ∈ S, ((G.star D x).card : ℝ) ≤ p/200) :
    ∃ f : V → Fin (count b p 0), Valid G D S p f :=
  assign_names G D pos sum degree (by simpa only [Nat.sub_zero] using count_room b p 0)

theorem paired_classes (pos : 0 < (p:ℝ))
    (sum : incidences G D A + incidences G D B ≤ b)
    (degree : ∀ x ∈ A ∪ B, ((G.star D x).card : ℝ) ≤ p/200) (s : ℤ) :
    ∃ (f : V → Fin (leftCount b p s)) (g : V → Fin (rightCount b p s)),
      Valid G D A p f ∧ Valid G D B p g := by
  obtain ⟨l,r⟩ := side_room b p s
  obtain ⟨f,ok⟩ := assign_names G D (S := A) pos (by omega : incidences G D A ≤ b)
    (fun x hx => degree x (mem_union_left _ hx)) l
  obtain ⟨g,good⟩ := assign_names G D (S := B) pos (by omega : incidences G D B ≤ b)
    (fun x hx => degree x (mem_union_right _ hx)) r
  exact ⟨f,g,ok,good⟩

end
end MultiTotal.Group
