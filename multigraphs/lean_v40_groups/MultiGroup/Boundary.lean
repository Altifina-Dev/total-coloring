import MultiGroup.Names
import MultiTotalNext.PadParts

/-! The load of each class counts distinct names. Restoring all
the ends at an original vertex preserves the local coloring test. -/

namespace MultiTotal.Group

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E C : Type} [DecidableEq C] (G : Graph V E) (D : Finset E)
    (A : Finset V) (f : V → C)

def weight : C → ℕ := loadAt A (fun x => (G.star D x).card) f

def boundary (c : C) := (A.filter fun x => f x = c).biUnion (G.star D)

theorem weight_total [Fintype C] : ∑ c, weight G D A f c = incidences G D A := by
  unfold weight loadAt incidences
  rw [sum_fiberwise]

theorem boundary_mem {e : E} {c : C} :
    e ∈ boundary G D A f c ↔ e ∈ D ∧
      (G.a e ∈ A ∧ f (G.a e) = c ∨ G.b e ∈ A ∧ f (G.b e) = c) := by
  simp only [boundary, mem_biUnion, mem_filter, Graph.mem_star, Inc]
  grind

theorem boundary_card (sep : ∀ e ∈ D, G.a e ∈ A → G.b e ∈ A → f (G.a e) ≠ f (G.b e))
    (c : C) : (boundary G D A f c).card = weight G D A f c := by
  apply card_biUnion
  intro x hx y hy ne
  obtain ⟨xa,xf⟩ := mem_filter.mp hx
  obtain ⟨ya,yf⟩ := mem_filter.mp hy
  refine disjoint_left.mpr fun e ex ey => ?_
  rw [Graph.mem_star] at ex ey
  obtain ⟨ed,xi⟩ := ex
  have yi := ey.2
  specialize sep e ed
  unfold Inc at xi yi
  grind

theorem restore {α : Type} (paint : E → α)
    (ok : ∀ c, Set.InjOn paint (boundary G D A f c)) {x : V} (hx : x ∈ A) :
    Set.InjOn paint (G.star D x) := by
  apply (ok (f x)).mono
  intro e he
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,he⟩

variable [Fintype E] {I : Type} (P : Parts I V)

theorem single {p : ℕ} {i : I} (fixed : P.opposite i = i) (sub : D ⊆ G.keptEdges P)
    (small : 50 * incidences G D (P.part i) < p) :
    (boundary G D (P.part i) (fun _ => ()) ()).card = incidences G D (P.part i) ∧
    50 * (boundary G D (P.part i) (fun _ => ()) ()).card < p := by
  have sep (e : E) (he : e ∈ D) (left : G.a e ∈ P.part i) (right : G.b e ∈ P.part i) :
      (fun _ : V => ()) (G.a e) ≠ (fun _ : V => ()) (G.b e) := by
    refine False.elim ((mem_filter.mp (sub he)).2 i ?_)
    rw [G.retained_ordinary P i fixed]
    exact mem_filter.mpr ⟨mem_univ _,left,right⟩
  rw [boundary_card G D (P.part i) _ sep]
  have eq : weight G D (P.part i) (fun _ => ()) () = incidences G D (P.part i) := by
    simp [weight,loadAt,incidences]
  rw [eq]
  exact ⟨rfl,small⟩

end
end MultiTotal.Group
