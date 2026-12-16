import MultiSwitch.Initial
import MultiMain.ProjectPairs

/-! Initial unused slots cannot increase an already positive multiplicity. -/

namespace MultiTotal.Switch

open Finset Graph Layers
open scoped Classical

variable {V E F I : Type} [Fintype E] [DecidableEq E] (G : Graph V E)

private theorem separate_names [Fintype F] [DecidableEq F] (H : Graph (Unit × V) F)
    (x y : V) :
    ((graph G H).bundle ((),x) ((),y)).card =
      (G.bundle x y).card + ((graph G H).bundle ((),x) ((),y) ∩ vertical E univ).card := by
  let B := (graph G H).bundle ((),x) ((),y)
  have both : B = (B ∩ copies Unit F univ) ∪ (B ∩ vertical E univ) := by
    ext e
    rcases e with ⟨k,e⟩ | f <;> simp
  have dis := (copies_vertical_disjoint Unit (univ : Finset E) (univ : Finset F)).mono
    (inter_subset_right (s₁ := B)) (inter_subset_right (s₁ := B))
  exact (congrArg Finset.card both).trans ((card_union_of_disjoint dis).trans (by
    rw [show B = (graph G H).bundle ((),x) ((),y) from rfl,bundle_copies_card,inter_univ]))

theorem initial_mult [Fintype V] [dv : DecidableEq V]
    (L Z : I → Finset V) (sep : ∀ i j, Disjoint (L i) (Z j))
    (R : Finset V) {μ : ℕ} (mp : 0 < μ)
    (old : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ) :
    let H := initial G univ L Z sep
    ∀ x : Unit × V, x.2 ∈ R → ∀ y : Unit × V, y.2 ∈ R →
      ((graph G (simpleNames H)).bundle x y).card ≤ μ := by
  have eq : dv = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst dv
  intro H
  rintro ⟨⟨⟩,x⟩ hx ⟨⟨⟩,y⟩ hy
  rw [separate_names]
  by_cases pos : 0 < (G.bundle x y).card
  · have no : ¬ H.Adj ((),x) ((),y) := fun h =>
      ((initial_adj G univ L Z sep _ _).mp h).1 (Stage.bundle_edge x y pos)
    rw [bundle_vertical,inter_univ,vertical,card_disjSum,card_empty,zero_add,
      simpleNames_bundle,ite_eq_right no,Nat.add_zero]
    exact old x hx y hy
  · rw [Nat.eq_zero_of_not_pos pos,zero_add]
    exact (vertical_simple G H ((),x) ((),y)).trans mp

end MultiTotal.Switch
