import MultiTotalNext.RoundSpanning
import MultiOdd.Away

/-!
Use the spanning subgraph on the uncolored names. Counting through the
subtype projection retains all parallel copies, including those marked
for the reserve. The degree and unmarked inside counts are supplied by
Graph.spanning_deg and Graph.spanning_inside.
-/

namespace MultiTotal.Attach

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] (G : Graph V E) (D : Finset E)

def slice (R : Finset E) : Finset ↥D := univ.filter (fun e => e.val ∈ R)

@[simp] theorem mem_slice {R : Finset E} {e : ↥D} : e ∈ slice D R ↔ e.val ∈ R := by
  simp [slice]

theorem restrict_count {M : Finset ↥D} {R : Finset E}
    (h : ∀ e : ↥D, e ∈ M ↔ e.val ∈ R) : M.card = (R ∩ D).card := by
  apply card_bij (fun e _ => e.val)
  · exact fun e he => mem_inter.mpr ⟨(h e).mp he,e.property⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    obtain ⟨hr,hd⟩ := mem_inter.mp he
    exact ⟨⟨e,hd⟩,(h ⟨e,hd⟩).mpr hr,rfl⟩

theorem restrict_star {R : Finset E} (h : R ⊆ D) (x : V) :
    ((G.spanning D).star (slice D R) x).card = (G.star R x).card := by
  have sub : G.star R x ⊆ D := (filter_subset _ _).trans h
  refine (restrict_count D (R := G.star R x) ?_).trans (congrArg card (inter_eq_left.mpr sub))
  intro e
  rw [mem_star,mem_star,mem_slice]
  rfl

section Counts

variable [Fintype E]

theorem restrict_boundary (U : Finset V) :
    ((G.spanning D).boundary U).card = (G.boundary U ∩ D).card := by
  apply restrict_count
  intro e
  simp only [boundary,mem_filter,mem_univ,true_and]
  rfl

theorem restrict_inside {R : Finset E} (h : R ⊆ D) (U : Finset V) :
    ((G.spanning D).inside U ∩ slice D R).card = (G.inside U ∩ R).card := by
  have sub : G.inside U ∩ R ⊆ D := inter_subset_right.trans h
  refine (restrict_count D (R := G.inside U ∩ R) ?_).trans (congrArg card (inter_eq_left.mpr sub))
  intro e
  simp only [mem_inter,mem_slice,inside,mem_filter,mem_univ,true_and]
  rfl

theorem restrict_away (U : Finset V) (x : V) :
    (Odd.away (G.spanning D) U x).card = (Odd.away G U x ∩ D).card := by
  apply restrict_count
  intro e
  simp only [Odd.away,mem_star,mem_filter,mem_univ,true_and]
  rfl

theorem restrict_away_filter (U : Finset V) (x : V) :
    (Odd.away (G.spanning D) U x).card =
      (G.star (D.filter (fun e => G.a e ∉ U ∧ G.b e ∉ U)) x).card := by
  rw [restrict_away]
  apply congrArg card
  ext e
  simp only [mem_inter,Odd.away,mem_star,mem_filter,mem_univ,true_and]
  grind

theorem restrict_bundle (x y : V) :
    ((G.spanning D).bundle x y).card = (G.bundle x y ∩ D).card := by
  apply restrict_count
  intro e
  simp only [bundle,mem_filter,mem_univ,true_and]
  rfl

theorem restrict_bundle_le (x y : V) :
    ((G.spanning D).bundle x y).card ≤ (G.bundle x y).card :=
  (restrict_bundle G D x y).trans_le (card_le_card inter_subset_left)

end Counts

section Colors

variable {α : Type} (c : ↥D → α) (defaultColor : α)

def extend (e : E) := if h : e ∈ D then c ⟨e,h⟩ else defaultColor

theorem extend_mem {e : E} (h : e ∈ D) :
    extend D c defaultColor e = c ⟨e,h⟩ := by simp [extend,h]

theorem extend_out {e : E} (h : e ∉ D) :
    extend D c defaultColor e = defaultColor := by simp [extend,h]

theorem extend_proper (hc : ∀ x, Set.InjOn c ((G.spanning D).star univ x)) :
    ∀ x, Set.InjOn (extend D c defaultColor) (G.star D x) := by
  intro x e he f hf eq
  obtain ⟨ed,ei⟩ := G.mem_star.mp he
  obtain ⟨fd,fi⟩ := G.mem_star.mp hf
  rw [extend_mem D c defaultColor ed,extend_mem D c defaultColor fd] at eq
  have hitE : (⟨e,ed⟩ : ↥D) ∈ (G.spanning D).star univ x :=
    (G.spanning D).mem_star.mpr ⟨mem_univ _,ei⟩
  have hitF : (⟨f,fd⟩ : ↥D) ∈ (G.spanning D).star univ x :=
    (G.spanning D).mem_star.mpr ⟨mem_univ _,fi⟩
  exact congrArg Subtype.val (hc x hitE hitF eq)

end Colors
end
end MultiTotal.Attach
