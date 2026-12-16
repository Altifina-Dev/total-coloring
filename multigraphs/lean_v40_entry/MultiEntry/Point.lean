import MultiFactors.Track

/-! Local counts depend only on a fixed predicate on the star.
All these counts change by at most the number of modified names
at the vertex, even for overlapping class labels. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

def AtVertex (G : Graph V E) (x : V) (f : Finset E → ℕ) : Prop :=
  ∃ q : E → Prop, ∀ S, f S = ((G.star S x).filter q).card

variable {x : V} {f : Finset E → ℕ}

theorem AtVertex.bound (h : AtVertex G x f) (S : Finset E) :
    f S ≤ (G.star S x).card := by
  obtain ⟨q,hq⟩ := h
  rw [hq]
  exact card_filter_le _ _

theorem AtVertex.plus [DecidableEq E] (h : AtVertex G x f) (sub : A \ B ⊆ D) :
    f A ≤ f B + (G.star D x).card := by
  obtain ⟨q,hq⟩ := h
  rw [hq,hq]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  obtain ⟨hit,test⟩ := mem_filter.mp he
  obtain ⟨ha,inc⟩ := G.mem_star.mp hit
  by_cases hb : e ∈ B
  · exact mem_union_left _ (mem_filter.mpr ⟨G.mem_star.mpr ⟨hb,inc⟩,test⟩)
  · exact mem_union_right _ (G.mem_star.mpr ⟨sub (mem_sdiff.mpr ⟨ha,hb⟩),inc⟩)

theorem AtVertex.change [DecidableEq E] (h : AtVertex G x f) (left : A \ B ⊆ D)
    (right : B \ A ⊆ D) : |(f B:ℝ) - f A| ≤ (G.star D x).card := by
  have a : (f A:ℝ) ≤ f B + ((G.star D x).card:ℝ) := by exact_mod_cast h.plus left
  have b : (f B:ℝ) ≤ f A + ((G.star D x).card:ℝ) := by exact_mod_cast h.plus right
  exact abs_sub_le_iff.mpr ⟨by linarith only [b],by linarith only [a]⟩

theorem at_degree (G : Graph V E) (x : V) :
    AtVertex G x (fun S => (G.star S x).card) :=
  ⟨fun _ => True, fun S => by simp⟩

variable (P) (x)

theorem at_class (i : Fin p) : AtVertex G x (fun S => P.cl S x i) := by
  refine ⟨fun e => P.lab x e i = true,fun S => ?_⟩
  apply congrArg Finset.card
  ext e
  simp only [mem_filter]

theorem at_bag [DecidableEq E] : AtVertex G x (fun S => (P.bag S x).card) := by
  refine ⟨fun e => e ∈ P.R ∧ P.u e = x,fun S => ?_⟩
  apply congrArg Finset.card
  ext e
  simp only [Plan.bag,Factor.row,Plan.saved,mem_filter,Graph.mem_star,mem_inter]
  constructor
  · rintro ⟨⟨hs,hr⟩,rfl⟩
    have inc : G.Inc (P.u e) e := by
      rcases (P.reserve e hr).1 with ⟨a,_⟩ | ⟨_,a⟩
      · exact Or.inl a
      · exact Or.inr a
    exact ⟨⟨hs,inc⟩,hr,rfl⟩
  · exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩

theorem at_cell (t : CellTest V J)
    (start : ∀ a b, t.forward P.X P.W P.cell P.side a b → a = x) :
    AtVertex G x (fun S => P.count S t) := by
  let q := cellMatch G P.X P.W P.cell P.side P.realEdge t
  refine ⟨q,fun S => ?_⟩
  apply congrArg Finset.card
  ext e
  simp only [mem_filter,Graph.mem_star]
  refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  exact h.2.2.imp (start _ _) (start _ _)

theorem at_reps : AtVertex G x (fun S => P.count S (.reps x)) :=
  at_cell P x _ fun _ _ h => h.1

theorem at_group (i : J) : AtVertex G x (fun S => P.count S (.group x i)) :=
  at_cell P x _ fun _ _ h => h.1

theorem at_into (i : J) : AtVertex G x (fun S => P.count S (.into x i)) :=
  at_cell P x _ fun _ _ h => h.1

end
end MultiTotal.Entry
